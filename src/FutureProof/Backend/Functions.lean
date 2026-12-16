module

public import FutureProof.Backend.Calls
public import FutureProof.Backend.Recipes
public import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Backend.Calls
public meta import FutureProof.Backend.Recipes
public meta import FutureProof.Frontend.Diagnostics

@[expose] public section

open Lean Elab Term Meta

universe inputLevel measureLevel

set_option linter.unusedVariables false in
@[inline] def FutureProof.preserveTerminationInput {inputType : Sort inputLevel} {measureType : Sort measureLevel}
    (input : inputType) (measure : measureType) : measureType := measure

@[simp] theorem FutureProof.preserveTerminationInput_eq {inputType : Sort inputLevel} {measureType : Sort measureLevel}
    (input : inputType) (measure : measureType) :
    preserveTerminationInput input measure = measure := rfl

meta section

syntax dslSyntax("decreases" "(" withoutForbidden(term) ")" (" using" "(" withoutForbidden(term) ")")?) : terminationClause
syntax dslSyntax("decreases" "structurally" "(" withoutForbidden(term) ")") : terminationClause

syntax:lead (name := typedPythonLambda) dslSyntax("lambda " "(" withoutForbidden(sepBy(proofParam, ", ")) ")" ": " term) : term
syntax:lead (name := functionType) atomic("(" withoutForbidden(sepBy(term, ", ")) ")" " -> ") term : term
syntax:lead (name := dependentFunctionType) atomic("(" withoutForbidden(sepBy1(proofParam, ", ")) ")" " -> ") term : term
syntax (name := functionDeclaration) dslSyntax("fn " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")? " -> " FutureProof.returnType (ppSpace terminationClause)?
  " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command
syntax (name := mutualFunctions) dslSyntax("mutual " "{" (ppLine command)* ppDedent(ppLine) "}") : command

syntax:max (name := FutureProof.functionBody) "function_body% " str "[" ident,* "]" term : term

@[term_elab FutureProof.functionBody]
def FutureProof.elaborateFunctionBody : TermElab := fun source expected => do
  let `(function_body% $owner:str [$names:ident,*] $body:term) := source | throwUnsupportedSyntax
  withDiagnostic s!"function {owner.getString}" body expected do
    let expected ← expected.mapM instantiateMVars
    let elaborate := elaborateCallableBody body expected (names.getElems.map (·.getId))
    if expected.any Expr.hasLevelMVar then withUniverseInference elaborate else elaborate

def FutureProof.mutualCommands (source : Syntax) : MacroM (Array (TSyntax `command)) := do
  let `(command| mutual { $members:command* }) := source | Macro.throwErrorAt source "invalid mutual function group"
  if members.isEmpty then Macro.throwErrorAt source "mutual function group is empty"
  let mut names : Array Name := #[]
  for member in members do
    unless member.raw.isOfKind ``functionDeclaration do Macro.throwErrorAt member "mutual function group accepts only fn declarations"
    let name := member.raw[1].getId.eraseMacroScopes
    if names.contains name then Macro.throwErrorAt member "duplicate mutual function: {name}"
    names := names.push name
  return members

def FutureProof.casePattern : Lean.Parser.Parser := Lean.Parser.withForbidden "{" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat proofCase
syntax (name := proofCaseBranch) dslSyntax("case " sepBy1(FutureProof.casePattern, ", ")
  " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : proofCase
syntax:lead (name := functionalMatch) dslSyntax("match " "(" sepBy1(Lean.Parser.Term.matchDiscr, ", ") ")"
  " {" (ppLine proofCase)* ppDedent(ppLine) "}") : term
syntax:max (name := emptyProofCall) term:max dslSyntax(noWs "(" ")") : term
syntax:max (name := listHeadTail) dslSyntax("[" term "," "*" term "]") : term

macro_rules
  | `([$head:term, *$tail:term]) => `(List.cons $head $tail)
  | `(lambda ($parameters:proofParam,*) : $body:term) => do
      let value ← if parameters.getElems.isEmpty then `(zero_call% $body:term)
        else FutureProof.bindParameters parameters.getElems body true
      let count := Syntax.mkNumLit (toString parameters.getElems.size)
      `(no_implicit_lambda% (call_value% $count:num $value:term))
  | `(($inputs:term,*) -> $output:term) => do
      let mut result := output
      for input in inputs.getElems.toList.reverse do result ← `($input:term → $result:term)
      let count := Syntax.mkNumLit (toString inputs.getElems.size)
      `(call_signature% $count:num 0 $result:term)
  | `(($inputs:proofParam,*) -> $output:term) => do
      let signature ← FutureProof.bindParameters inputs.getElems output false
      let count := Syntax.mkNumLit (toString inputs.getElems.size)
      `(call_signature% $count:num 2 $signature:term)

@[term_elab emptyProofCall]
def FutureProof.elaborateEmptyCall : TermElab := fun source expectedType? =>
  withDiagnostic "call" source expectedType? do
    let `($function:term()) := source | throwErrorAt source "invalid empty call"
    elaborateCall source function #[] expectedType?

@[term_elab functionalMatch]
def FutureProof.elaborateMatch : TermElab := fun source expectedType? =>
  withDiagnostic "match" source expectedType? do
    let `(match ($discriminants:matchDiscr,*) { $branches:proofCase* }) := source | throwErrorAt source "invalid case expression"
    let alternatives ← branches.mapM fun branch => do
      let `(proofCase| case $patterns:term,* { $steps:proofStmt* return $result:term; }) := branch
        | throwErrorAt branch "invalid case branch"
      `(Parser.Term.matchAltExpr| | $patterns:term,* => proof { $steps:proofStmt* return $result:term; })
    let lowered ← if branches.isEmpty then do
      let inputs ← discriminants.getElems.mapM fun input => match input with
        | `(matchDiscr| $value:term) | `(matchDiscr| $_:ident : $value:term) => pure value
        | other => throwErrorAt other "invalid case input"
      `(nomatch $inputs:term,*)
    else `(match $discriminants:matchDiscr,* with $alternatives:matchAlt*)
    elabTermEnsuringType lowered expectedType?

def FutureProof.terminationParameterNames (type : Expr) : MetaM (Array Name) := do
  let count ← declaredCallParameterCount type
  forallBoundedTelescope (← whnf type) (some count) fun inputs _ => do
    let names ← inputs.mapM fun input => return (← input.fvarId!.getDecl).userName.eraseMacroScopes
    let mut chosen : Array Name := #[]
    for index in [:names.size] do
      let mut name := names[index]!
      if name.isAnonymous || (names.extract (index + 1) names.size).contains name || chosen.contains name then
        let mut suffix := index
        name := Name.mkSimple s!"input{suffix}"
        while names.contains name || chosen.contains name do
          suffix := suffix + 1
          name := Name.mkSimple s!"input{suffix}"
      chosen := chosen.push name
    return chosen

def FutureProof.terminationParameterInputs (signature : Term) : Command.CommandElabM (Array Ident × Array Bool) :=
  Command.liftTermElabM do
    let saved ← Term.saveState
    try
      let type ← withoutErrToSorry <| elabType signature
      let type ← if type.hasLevelMVar then withUniverseInference <| ensureComplete signature type
        else ensureComplete signature type
      let names ← terminationParameterNames type
      let hidden ← declaredCallHiddenParameters type
      unless names.size == hidden.size do throwError "invalid DSL termination parameter metadata"
      return (names.map (mkIdentFrom signature ·), hidden)
    finally
      saved.restore (restoreInfo := true)

def FutureProof.lowerFunctionDeclaration (name : Ident) (parameters : Array (TSyntax `proofParam))
    (output : Term) (termination? : Option (TSyntax `terminationClause))
    (steps : Array (TSyntax `proofStmt)) (result : Term) (recursiveNames : Array Name := #[])
    : Command.CommandElabM (TSyntax `command) := do
  let body ← `(show $output:term from proof { $steps:proofStmt* return $result:term; })
  let signature ← liftMacroM <| bindParameters parameters output false
  let count := Syntax.mkNumLit (toString parameters.size)
  let signature ← `(call_signature% $count:num 1 $signature:term)
  let body ← if parameters.isEmpty then `(zero_call% $body:term) else liftMacroM <| bindParameters parameters body true
  let owner := Syntax.mkStrLit name.getId.eraseMacroScopes.toString
  let currentNamespace ← getCurrNamespace
  let recursiveNames := if recursiveNames.isEmpty then #[declarationFullName currentNamespace name.getId] else recursiveNames
  let recursiveIdentifiers := recursiveNames.map mkIdent
  let body ← `(no_implicit_lambda% (function_body% $owner:str [$recursiveIdentifiers:ident,*] $body:term))
  let some termination := termination? | `(command| def $name:ident : $signature:term := $body:term)
  let (inputs, hidden) ← terminationParameterInputs signature
  match termination with
  | `(terminationClause| decreases structurally($measure:term)) =>
      `(command| def $name:ident : $signature:term := $body:term termination_by structural $inputs:ident* => $measure:term)
  | `(terminationClause| decreases($measure:term) $[using($evidence:term)]?) =>
      let mut preserved := measure
      for index in [:inputs.size] do
        unless hidden[index]! do
          let input := inputs[index]!
          preserved ← `(FutureProof.preserveTerminationInput $input:ident $preserved:term)
      if let some evidence := evidence then
        `(command| def $name:ident : $signature:term := $body:term
          termination_by $inputs:ident* => $preserved:term
          decreasing_by all_goals (simp_wf <;> exact $evidence:term))
      else
        `(command| def $name:ident : $signature:term := $body:term
          termination_by $inputs:ident* => $preserved:term
          decreasing_by all_goals (simp_wf <;> first | decreasing_tactic | exact (derive { arithmetic [] })))
  | other => throwErrorAt other "invalid recursion measure"

def FutureProof.exposeTypeFunction (name : Ident) : Command.CommandElabM Unit := do
  let names ← Command.liftCoreM <| realizeGlobalConstWithInfos name
  unless names.length == 1 do throwErrorAt name "function declaration does not identify one constant"
  let information ← getConstInfo names[0]!
  let typeFunction ← Command.liftTermElabM do
    forallTelescopeReducing information.type fun _ output => return (← withTransparency .default (whnf output)).isSort
  if typeFunction then Command.elabCommand (← `(command| attribute [reducible] $name:ident))

elab_rules : command
  | `(command| fn $name:ident $[($parameters:proofParam,*)]? -> $output:term $[$termination:terminationClause]?
      { $steps:proofStmt* return $result:term; }) => do
    Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
      FutureProof.withCommandDiagnostic s!"function {name.getId}" (← getRef) do
        let params := parameters.map (·.getElems) |>.getD #[]
        Command.elabCommand (← FutureProof.lowerFunctionDeclaration name params output termination steps result)
        FutureProof.exposeTypeFunction name

@[command_elab mutualFunctions]
def FutureProof.elaborateMutualFunctions : Command.CommandElab := fun source =>
  Command.withScope (fun scope => {scope with opts := Elab.async.set (declarationOptions scope.opts) false}) <|
    withCommandDiagnostic "mutual functions" source do
      let members ← liftMacroM (mutualCommands source)
      let namespaceName ← getCurrNamespace
      let recursiveNames := members.map (fun member => declarationFullName namespaceName member.raw[1].getId)
      let declarations ← members.mapM fun member => withRef member do
        let `(command| fn $name:ident $[($parameters:proofParam,*)]? -> $output:term $[$termination:terminationClause]?
            { $steps:proofStmt* return $result:term; }) := member | throwErrorAt member "invalid mutual function group"
        let params := parameters.map (·.getElems) |>.getD #[]
        lowerFunctionDeclaration name params output termination steps result recursiveNames
      Command.elabCommand (← `(command| mutual $declarations:command* end))
      for member in members do exposeTypeFunction ⟨member.raw[1]⟩

end
end
