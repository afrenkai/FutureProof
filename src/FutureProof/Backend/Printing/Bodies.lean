module

public import FutureProof.Backend.Interfaces
public import FutureProof.Backend.Printing.Values
public import FutureProof.Backend.Equality

@[expose] public meta section

open Lean Meta PrettyPrinter Delaborator SubExpr

namespace FutureProof.Printing.Bodies

def chainParts (value : Term) : Array Term :=
  match value with
  | `(chain { $[$steps:term;]* }) => steps
  | other => #[other]

@[delab app.Eq.trans]
def equalityChain : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 6 do Delaborator.failure
  let left ← withNaryArg 4 delab
  let right ← withNaryArg 5 delab
  let steps := chainParts left ++ chainParts right
  `(chain { $[$steps:term;]* })

@[delab app.Trans.trans]
def relationChain : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 12 do Delaborator.failure
  let left ← withNaryArg 10 delab
  let right ← withNaryArg 11 delab
  let steps := chainParts left ++ chainParts right
  `(chain { $[$steps:term;]* })

set_option linter.unusedVariables false

abbrev blockParts := FutureProof.proofParts

def withReadableOverApp (arity : Nat) (render : Delab) : Delab := do
  let expression ← getExpr
  let count := expression.getAppNumArgs
  unless count ≥ arity do Delaborator.failure
  let printed ← withOverApp arity render
  if count == arity || !printed.raw.isOfKind ``Lean.Parser.Term.app then return printed
  let function : Term := ⟨printed.raw[0]⟩
  let arguments := printed.raw[1].getArgs
  if arguments.any (fun argument => argument.isOfKind ``Lean.Parser.Term.namedArgument) then return printed
  let extra := count - arity
  let type ← inferType (expression.getBoundedAppFn extra)
  Printing.callApplications type function (expression.getBoundedAppArgs extra)
    (arguments.map fun argument => (⟨argument⟩ : Term))

@[delab app.Iff.mp, delab app.Iff.mpr, delab app.Iff.forward, delab app.Iff.backward]
def equivalenceDirection : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 3 do
  let expression ← getExpr
  let related ← withNaryArg 2 delab
  let isForward := expression.getAppFn.isConstOf ``Iff.mp || expression.getAppFn.isConstOf ``Iff.forward
  let method := mkIdent (if isForward then `forward else `backward)
  `(($related:term).$method:ident)

@[delab app.Eq.symm]
def reversedEquality : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 4 do
  let expression ← getExpr
  let operation ← Values.constructorReference ``FutureProof.reverseEquality expression.getAppFn.constLevels!
  let evidence ← withNaryArg 3 delab
  `($operation:term($evidence:term))

@[delab app.congrArg]
def mappedEquality : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 6 do
  let expression ← getExpr
  let type ← inferType expression.getAppArgs[4]!
  let function ← withNaryArg 4 (Values.valueWithType (markCallType type 1))
  let evidence ← withNaryArg 5 delab
  let operation ← Values.constructorReference ``FutureProof.mapEquality expression.getAppFn.constLevels!
  `($operation:term($function:term, $evidence:term))

def combinedEquality : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 10 do
  let expression ← getExpr
  let type ← inferType expression.getAppArgs[3]!
  let function ← withNaryArg 3 (Values.valueWithType (markCallType type 2))
  let first ← withNaryArg 8 delab
  let second ← withNaryArg 9 delab
  let operation ← Values.constructorReference ``FutureProof.combineEqualities expression.getAppFn.constLevels!
  `($operation:term($function:term, $first:term, $second:term))

@[delab app.Eq.ndrec]
def substitutedValue : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 6 do
  let expression ← getExpr
  let familyType ← inferType expression.getAppArgs[2]!
  let family ← withNaryArg 2 (Values.valueWithType (markCallType familyType 1))
  let relation ← withNaryArg 5 delab
  let valueType ← inferType expression.getAppArgs[3]!
  let value ← withNaryArg 3 (Values.valueWithType valueType)
  let operation ← Values.constructorReference ``FutureProof.substitute expression.getAppFn.constLevels!.reverse
  `($operation:term($family:term, $relation:term, $value:term))

@[delab letE]
def localBindings : Delab := whenPPOption futureproof.pretty.get do
  let .letE name type value body nondependent ← getExpr | Delaborator.failure
  let interfaceScope := match type with
    | .mdata information body => information.getBool `FutureProof.interfaceScope
    | other => false
  let chosen ← getUnusedName name body
  let printedValue ← descend value 1 (Values.valueWithType type)
  let (name, output) ← withLetDecl chosen type value (nondep := nondependent) fun binding => do
    let output ← if interfaceScope then
      withLocalInstances [← binding.fvarId!.getDecl] (descend (body.instantiate1 value) 2 delab)
    else descend (body.instantiate1 binding) 2 delab
    return (← mkAnnotatedIdent chosen binding, output)
  if interfaceScope then
    if let `(using($remaining:term,*) $result:term) := output then
      return ← `(using($printedValue:term, $remaining:term,*) $result:term)
    return ← `(using($printedValue:term) $output:term)
  let (steps, result) := blockParts output
  let printedType ← descend type 0 delab
  `(proof { const $name:ident : $printedType:term from $printedValue:term; $steps:proofStmt* $result:term })

@[delab app.ite]
def conditional : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 5 do
  let expression ← getExpr
  let type := expression.getAppArgs[0]!
  let condition ← withNaryArg 1 delab
  let yes ← withNaryArg 3 (Values.valueWithType type)
  let no ← withNaryArg 4 (Values.valueWithType type)
  let (yesSteps, yesResult) := blockParts yes
  let (noSteps, noResult) := blockParts no
  `(if ($condition:term) { $yesSteps:proofStmt* return $yesResult:term; }
    else { $noSteps:proofStmt* return $noResult:term; })

def typedAlternative (type : Expr) (count : Nat) (value : Expr) : MetaM Expr := do
  forallBoundedTelescope type (some count) fun parameters output => do
    unless (← resolveCallSignature? output).isSome do return value
    let body := (mkAppN value parameters).headBeta
    mkLambdaFVars parameters (← retargetCallValue body output)

def typedAlternatives (expression : Expr) (counts : Array Nat) : MetaM Expr := do
  let arguments := expression.getAppArgs
  if arguments.size < counts.size then return expression
  let first := arguments.size - counts.size
  let mut type ← inferType expression.getAppFn
  let mut typed := #[]
  for index in [:arguments.size] do
    let .forallE name domain output information ← whnf type | return expression
    let argument := arguments[index]!
    let value ← if index < first then pure argument
      else typedAlternative domain counts[index - first]! argument
    typed := typed.push value
    type := output.instantiate1 argument
  return mkAppN expression.getAppFn typed

@[delab app.dite]
def conditionalEvidence : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 5 do
  let expression ← typedAlternatives (← getExpr) #[1, 1]
  let printed ← withTheReader SubExpr (fun context => {context with expr := expression}) delabDIte
  let `(if $evidence:ident : $condition:term then $yes:term else $no:term) := printed | Delaborator.failure
  let (yesSteps, yesResult) := blockParts yes
  let (noSteps, noResult) := blockParts no
  `(if ($evidence:ident : $condition:term) { $yesSteps:proofStmt* return $yesResult:term; }
    else { $noSteps:proofStmt* return $noResult:term; })

@[delab app.cond]
def booleanConditional : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 4 do
  let expression ← getExpr
  let type := expression.getAppArgs[0]!
  let condition ← withNaryArg 1 delab
  let yes ← withNaryArg 2 (Values.valueWithType type)
  let no ← withNaryArg 3 (Values.valueWithType type)
  let (yesSteps, yesResult) := blockParts yes
  let (noSteps, noResult) := blockParts no
  let trueCase ← Values.constructorReference ``Bool.true []
  let falseCase ← Values.constructorReference ``Bool.false []
  `(match ($condition:term) {
    case $trueCase:term { $yesSteps:proofStmt* return $yesResult:term; }
    case $falseCase:term { $noSteps:proofStmt* return $noResult:term; }
  })

def caseBranches (patterns : Array (Syntax.TSepArray `term ",")) (bodies : Array Term) :
    DelabM (Array (TSyntax `proofCase)) := do
  unless patterns.size == bodies.size do Delaborator.failure
  patterns.mapIdxM fun index inputs => do
    let (steps, result) := blockParts bodies[index]!
    `(proofCase| case $inputs:term,* { $steps:proofStmt* return $result:term; })

@[delab app]
def matchValue : Delab := whenPPOption futureproof.pretty.get do
  let .const name levels := (← getExpr).getAppFn | Delaborator.failure
  let some information ← getMatcherInfo? name | Delaborator.failure
  withReadableOverApp information.arity do
    let expression ← typedAlternatives (← getExpr) information.altNumParams
    let printed ← withTheReader SubExpr (fun context => {context with expr := expression}) delabAppMatch
    match printed with
    | `(match $inputs:matchDiscr,* with $[| $patterns:term,* => $bodies:term]*) =>
      let branches ← caseBranches patterns bodies
      `(match ($inputs:matchDiscr,*) { $branches:proofCase* })
    | `(match (motive := $motive:term) $inputs:matchDiscr,* with $[| $patterns:term,* => $bodies:term]*) =>
      let branches ← caseBranches patterns bodies
      let output ← withType delab
      `((match ($inputs:matchDiscr,*) { $branches:proofCase* } : $output:term))
    | `(nomatch $inputs:term,*) =>
      let inputs ← inputs.getElems.mapM fun value => `(matchDiscr| $value:term)
      `(match ($inputs:matchDiscr,*) {})
    | other => Delaborator.failure

@[delab app.List.cons]
def listPattern : Delab := whenPPOption futureproof.pretty.get do
  unless (← read).inPattern && (← getExpr).getAppNumArgs == 3 do Delaborator.failure
  let head ← withNaryArg 1 delab
  let tail ← withNaryArg 2 delab
  `([$head:term, *$tail:term])

end FutureProof.Printing.Bodies
