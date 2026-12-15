module

public import FutureProof.Backend.Calls
public import FutureProof.Backend.Recipes
public import FutureProof.Frontend.Diagnostics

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
syntax:lead (name := functionType) dslSyntax("fn" "(" withoutForbidden(sepBy(term, ", ")) ")" " returns" "(" withoutForbidden(term) ")") : term
syntax:lead (name := dependentFunctionType) dslSyntax("fn" "(" withoutForbidden(sepBy1(proofParam, ", ")) ")" " returns" "(" withoutForbidden(term) ")") : term
syntax (name := functionDeclaration) dslSyntax("fn" ident "(" withoutForbidden(sepBy(proofParam, ",")) ")" " returns" "(" withoutForbidden(term) ")" (ppSpace terminationClause)?
  " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command
syntax (name := functionExpression) dslSyntax("fn" ident "(" withoutForbidden(sepBy(proofParam, ",")) ")"
  " : " term (ppSpace terminationClause)? " := " term) : command

def FutureProof.normalizeFunctionDeclaration (source : TSyntax `command) : MacroM (TSyntax `command) :=
  match source with
  | `(command| fn $name:ident ($parameters:proofParam,*) : $output:term $[$termination:terminationClause]? := $body:term) => do
      let (steps, result) := FutureProof.proofParts body
      `(command| fn $name:ident ($parameters:proofParam,*) returns ($output:term) $[$termination:terminationClause]? {
        $steps:proofStmt* return $result:term;
      })
  | other => pure other

@[macro functionExpression]
def FutureProof.expandFunctionExpression : Macro := fun source =>
  return (← normalizeFunctionDeclaration ⟨source⟩).raw

syntax (name := mutualFunctions) dslSyntax("mutual " "{" (ppLine command)* ppDedent(ppLine) "}") : command

def FutureProof.mutualMemberTag (name : String) : Name :=
  Name.str `FutureProof.mutualMember name

def FutureProof.withFunctionOwner (name : String) (action : TermElabM value) : TermElabM value := do
  try withoutErrToSorry action
  catch error =>
    match error with
    | .error source message => throw (.error source (message.tagged (mutualMemberTag name)))
    | other => throw other

syntax:max (name := FutureProof.functionBody) "function_body% " str "[" ident,* "]" term : term
syntax:max (name := FutureProof.functionEvidence) "function_evidence% " str term : term

@[term_elab FutureProof.functionBody]
def FutureProof.elaborateFunctionBody : TermElab := fun source expected => do
  let `(function_body% $owner:str [$names:ident,*] $body:term) := source | throwUnsupportedSyntax
  withFunctionOwner owner.getString <|
    withDiagnostic s!"function {owner.getString}" body expected do
      let expected ← expected.mapM instantiateMVars
      let elaborate := elaborateCallableBody body expected (names.getElems.map (·.getId))
      if expected.any Expr.hasLevelMVar then withUniverseInference elaborate else elaborate

@[term_elab FutureProof.functionEvidence]
def FutureProof.elaborateFunctionEvidence : TermElab := fun source expected =>
  withFunctionOwner (source[1].isStrLit?.getD "") do
    if ← nativeDraftInspectionEnabled then
      let some goal := expected | throwError "recursion evidence needs an expected goal"
      let goal ← instantiateMVars goal
      let placeholder ← draftPlaceholder goal (allowPendingProofs := true)
      pushInfoLeaf <| .ofCustomInfo {stx := source, value := Dynamic.mk ({
        session := futureproof.draftSession.get (← getOptions), owner := source[1].isStrLit?.getD ""
        namespacePrefix := ← getCurrNamespace, openDecls := ← getOpenDecls, expression := source[2]
        goal, context := ← getLCtx, metacontext := ← getMCtx, localInstances := ← getLocalInstances, placeholder
      } : NativeEvidence)}
      return placeholder
    elabTermEnsuringType source[2] expected

syntax:max (name := FutureProof.automaticFunctionEvidence) "automatic_evidence%" : term

@[term_elab FutureProof.automaticFunctionEvidence]
def FutureProof.elaborateAutomaticEvidence : TermElab := fun source expected => do
  let options ← getOptions
  try
    withOptions (fun options => futureproof.diagnosticsJson.set options true) <|
      withDiagnostic "automatic decrease" source expected do
        let proofSource ← `(by first | decreasing_tactic | exact (derive { arithmetic [] }))
        ensureComplete source (← elabTermEnsuringType proofSource expected)
  catch error =>
    if error matches .internal .. then throw error
    let diagnostic ← withOptions (fun options => futureproof.diagnosticsJson.set options true) <|
      diagnosticException "automatic decrease" source expected error
    let .ok value := Json.parse (← diagnostic.toMessageData.toString) | throw diagnostic
    let code := (value.getObjValAs? String "code").toOption.getD ""
    let value := if ["dsl.proof_failed", "dsl.termination", "dsl.incomplete_proof"].contains code then
      value.setObjVal! "message" (toJson "Automatic reasoning could not verify that this recursive call gets smaller.")
        |>.setObjVal! "hint" (toJson "Supply a using(...) proof after decreases(...), or repair the measure and recursive arguments.")
    else value
    let value := value.setObjVal! "operation" (toJson "automatic decrease")
    let .ok rendered := (fromJson? value : Except String Diagnostic) | throw diagnostic
    let text := if futureproof.diagnosticsJson.get options then value.compress else rendered.render
    throw (.error diagnostic.getRef (.tagged `FutureProof.diagnostic text))

syntax:max (name := FutureProof.functionMeasure) "function_measure% " str term : term

@[term_elab FutureProof.functionMeasure]
def FutureProof.elaborateFunctionMeasure : TermElab := fun source expected =>
  withFunctionOwner (source[1].isStrLit?.getD "") <|
    withDiagnostic "measure" source[2] expected do
      elabTermEnsuringType source[2] expected

def FutureProof.mutualCommands (source : Syntax) : MacroM (Array (TSyntax `command)) := do
  let `(command| mutual { $members:command* }) := source
    | Macro.throwErrorAt source "invalid mutual function group"
  if members.isEmpty then Macro.throwErrorAt source "mutual function group is empty"
  let members ← members.mapM fun member => withRef member (normalizeFunctionDeclaration ⟨member⟩)
  let mut names : Array Name := #[]
  for member in members do
    unless member.raw.isOfKind ``functionDeclaration do
      Macro.throwErrorAt member "mutual function group accepts only fn declarations"
    let name := member.raw[1].getId.eraseMacroScopes
    if names.contains name then Macro.throwErrorAt member "duplicate mutual function: {name}"
    names := names.push name
  return members

def FutureProof.casePattern : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "{" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat proofCase
syntax (name := proofCaseBranch) dslSyntax("case " sepBy1(FutureProof.casePattern, ", ")
  " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : proofCase
syntax:lead (name := functionalMatch) dslSyntax("match " "(" sepBy1(Lean.Parser.Term.matchDiscr, ", ") ")"
  " {" (ppLine proofCase)* ppDedent(ppLine) "}") : term

syntax:max (name := emptyProofCall) term:max dslSyntax(noWs "(" ")") : term
syntax:max (name := listHeadTail) dslSyntax("[" term "," "*" term "]") : term



macro_rules
  | `([$head:term, *$tail:term]) => `(List.cons $head $tail)
  | `(lambda ($parameters:proofParam,*) : $body:term) =>
    do
      let value ← if parameters.getElems.isEmpty then `(zero_call% $body:term)
        else FutureProof.bindParameters parameters.getElems body true
      let count := Syntax.mkNumLit (toString parameters.getElems.size)
      `(no_implicit_lambda% (call_value% $count:num $value:term))
  | `(fn($inputs:term,*) returns($output:term)) => do
    let mut result := output
    for input in inputs.getElems.toList.reverse do
      result ← `($input:term → $result:term)
    let count := Syntax.mkNumLit (toString inputs.getElems.size)
    `(call_signature% $count:num 0 $result:term)
  | `(fn($inputs:proofParam,*) returns($output:term)) => do
    let signature ← FutureProof.bindParameters inputs.getElems output false
    let count := Syntax.mkNumLit (toString inputs.getElems.size)
    `(call_signature% $count:num 2 $signature:term)

@[term_elab emptyProofCall]
def FutureProof.elaborateEmptyCall : TermElab := fun source expectedType? => do
  withDiagnostic "call" source expectedType? do
    let `($function:term()) := source | throwErrorAt source "invalid empty call"
    elaborateCall source function #[] expectedType?

@[term_elab functionalMatch]
def FutureProof.elaborateMatch : TermElab := fun source expectedType? => do
  withDiagnostic "match" source expectedType? do
    let `(match ($discriminants:matchDiscr,*) { $branches:proofCase* }) := source
      | throwErrorAt source "invalid case expression"
    let alternatives ← branches.mapM fun branch => do
      let `(proofCase| case $patterns:term,* { $steps:proofStmt* return $result:term; }) := branch
        | throwErrorAt branch "invalid case branch"
      `(Parser.Term.matchAltExpr| | $patterns:term,* => proof { $steps:proofStmt* return $result:term; })
    let lowered ← if branches.isEmpty then do
      let inputs ← discriminants.getElems.mapM fun input => do
        match input with
        | `(matchDiscr| $value:term) => pure value
        | `(matchDiscr| $name:ident : $value:term) =>
          discard <| pure name
          pure value
        | other => throwErrorAt other "invalid case input"
      `(nomatch $inputs:term,*)
    else `(match $discriminants:matchDiscr,* with $alternatives:matchAlt*)
    elabTermEnsuringType lowered expectedType?

syntax:max (name := FutureProof.decreaseEvidence) "decrease_evidence% " term : term

@[term_elab FutureProof.decreaseEvidence]
def FutureProof.elaborateDecreaseEvidence : TermElab := fun source expected =>
  withDiagnostic "decrease" source[1] expected do
    elabTermEnsuringType source[1] expected

def FutureProof.terminationParameterNames (type : Expr) : MetaM (Array Name) := do
  let count ← declaredCallParameterCount type
  forallBoundedTelescope (← whnf type) (some count) fun inputs output => do
    discard <| pure output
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

def FutureProof.terminationParameters (signature : Term) : Command.CommandElabM (Array Ident) := do
  return (← terminationParameterInputs signature).1

def FutureProof.lowerFunctionDeclaration (name : Ident) (parameters : Array (TSyntax `proofParam))
    (output : Term) (termination? : Option (TSyntax `terminationClause))
    (steps : Array (TSyntax `proofStmt)) (result : Term) (recursiveNames : Array Name := #[])
    : Command.CommandElabM (TSyntax `command) := do
  let body ← `(show $output:term from proof { $steps:proofStmt* return $result:term; })
  let signature ← liftMacroM <| bindParameters parameters output false
  let count := Syntax.mkNumLit (toString parameters.size)
  let signature ← `(call_signature% $count:num 1 $signature:term)
  let body ← if parameters.isEmpty then `(zero_call% $body:term)
    else liftMacroM <| bindParameters parameters body true
  let owner := Syntax.mkStrLit name.getId.eraseMacroScopes.toString
  let currentNamespace ← getCurrNamespace
  let recursiveNames := if recursiveNames.isEmpty then #[declarationFullName currentNamespace name.getId] else recursiveNames
  let recursiveIdentifiers := recursiveNames.map mkIdent
  let body ← `(no_implicit_lambda% (function_body% $owner:str [$recursiveIdentifiers:ident,*] $body:term))
  let some termination := termination?
    | `(command| def $name:ident : $signature:term := $body:term)
  let (inputs, hidden) ← terminationParameterInputs signature
  match termination with
  | `(terminationClause| decreases structurally($measure:term)) =>
      `(command| def $name:ident : $signature:term := $body:term
        termination_by structural $inputs:ident* => $measure:term)
  | `(terminationClause| decreases($measure:term) $[using($evidence:term)]?) =>
      let mut preserved := measure
      for index in [:inputs.size] do
        unless hidden[index]! do
          let input := inputs[index]!
          preserved ← `(FutureProof.preserveTerminationInput $input:ident $preserved:term)
      if let some evidence := evidence then
        `(command| def $name:ident : $signature:term := $body:term
          termination_by $inputs:ident* => (function_measure% $owner:str $preserved:term)
          decreasing_by all_goals (simp_wf <;> exact (function_evidence% $owner:str (decrease_evidence% $evidence:term))))
      else
        `(command| def $name:ident : $signature:term := $body:term
          termination_by $inputs:ident* => (function_measure% $owner:str $preserved:term)
          decreasing_by all_goals (simp_wf <;> exact (function_evidence% $owner:str automatic_evidence%)))
  | other => throwErrorAt other "invalid recursion measure"

def FutureProof.exposeTypeFunction (name : Ident) : Command.CommandElabM Unit := do
  let names ← Command.liftCoreM <| realizeGlobalConstWithInfos name
  unless names.length == 1 do throwErrorAt name "function declaration does not identify one constant"
  let information ← getConstInfo names[0]!
  let typeFunction ← Lean.Elab.Command.liftTermElabM do
    forallTelescopeReducing information.type fun parameters output => do
      discard <| pure parameters
      return (← withTransparency .default (whnf output)).isSort
  if typeFunction then
    let declaration ← `(command| attribute [reducible] $name:ident)
    Lean.Elab.Command.elabCommand declaration

elab_rules : command
  | `(command| fn $name:ident ($parameters:proofParam,*) returns ($output:term) $[$termination:terminationClause]?
      { $steps:proofStmt* return $result:term; }) => do
    Lean.Elab.Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
      FutureProof.withCommandDiagnostic s!"function {name.getId}" (← getRef) do
        let declaration ← FutureProof.lowerFunctionDeclaration name parameters.getElems output termination steps result
        Lean.Elab.Command.elabCommand declaration
        FutureProof.exposeTypeFunction name

@[command_elab mutualFunctions]
def FutureProof.elaborateMutualFunctions : Command.CommandElab := fun source =>
  Command.withScope (fun scope => {scope with opts := Elab.async.set (declarationOptions scope.opts) false}) <|
    withCommandDiagnostic "mutual functions" source do
      let members ← liftMacroM (mutualCommands source)
      let namespaceName ← getCurrNamespace
      let recursiveNames := members.map (fun member => declarationFullName namespaceName member.raw[1].getId)
      let declarations ← members.mapM fun member => withRef member do
        let `(command| fn $name:ident ($parameters:proofParam,*) returns($output:term) $[$termination:terminationClause]?
            { $steps:proofStmt* return $result:term; }) := member
          | throwErrorAt member "invalid mutual function group"
        lowerFunctionDeclaration name parameters.getElems output termination steps result recursiveNames
      let lowered ← `(command| mutual $declarations:command* end)
      Command.elabCommand lowered
      for member in members do exposeTypeFunction ⟨member.raw[1]⟩

partial def FutureProof.containsFunctionDeclaration (source : Syntax) : Bool :=
  if #[``Parser.Term.quotedName, ``Parser.Term.doubleQuotedName, ``Parser.Term.dynamicQuot,
      `Lean.Parser.Term.quot, `Lean.Parser.Tactic.quot, `Lean.Parser.Tactic.quotSeq].contains source.getKind then false
  else source.isOfKind ``functionDeclaration || source.isOfKind ``functionExpression ||
    source.getArgs.any FutureProof.containsFunctionDeclaration

-- Native style linters run after the DSL elaboration scope has ended.
-- A DSL fn may return evidence without adopting Lean declaration conventions.
initialize
  Command.lintersRef.modify fun linters => linters.map fun linter =>
    if linter.name == ``Lean.Linter.DefProp.defPropLinter then
      {linter with run := fun source => do
        unless FutureProof.containsFunctionDeclaration source do linter.run source}
    else linter
