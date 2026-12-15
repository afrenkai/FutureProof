module

public import FutureProof.Backend.Proof
public import Lean.Elab.Calc

@[expose] public section

open Lean Elab Term Meta

namespace FutureProof

meta section EqualityCompiler

syntax (name := equalityChain) dslSyntax("chain " "{" (ppLine term ";")+ ppDedent(ppLine) "}") : term

def elaborateEqualityLinks (source : Syntax) (steps : Array Term) (expected? : Option Expr) :
    TermElabM Expr := do
    let expected? ← expected?.mapM fun goal => do
      let goal ← whnf goal
      unless goal.isAppOfArity ``Eq 3 do
        throwErrorAt source "chain expects an equality"
      pure goal
    let firstExpected? ← expected?.mapM fun goal => do
      let arguments := goal.getAppArgs
      let endpoint ← if steps.size == 1 then pure arguments[2]!
        else mkFreshExprMVar (some arguments[0]!)
      mkEq arguments[1]! endpoint
    let mut value ← elabTermEnsuringType steps[0]! firstExpected?
    let firstType ← whnf (← inferType value)
    unless firstType.isAppOfArity ``Eq 3 do
      throwErrorAt steps[0]! "chain expects an equality"
    let domain := firstType.getAppArgs[0]!
    let mut endpoint := firstType.getAppArgs[2]!
    for index in [1:steps.size] do
      let next ← if index + 1 == steps.size && expected?.isSome then
          pure expected?.get!.getAppArgs[2]!
        else mkFreshExprMVar (some domain)
      let goal ← mkEq endpoint next
      let step ← elabTermEnsuringType steps[index]! (some goal)
      value ← mkEqTrans value step
      endpoint ← instantiateMVars next
    ensureComplete source (← ensureHasType expected? value)

def chainRelation (source : Syntax) (type : Expr) : TermElabM (Expr × Expr × Expr) := do
  let type := (← instantiateMVars type).consumeMData.headBeta
  if let some relation ← getCalcRelation? type then return relation
  if let some relation ← getCalcRelation? (← whnf type) then return relation
  throwErrorAt source "chain expects a relation"

def elaborateRelationLinks (source : Syntax) (steps : Array Term) (expected? : Option Expr) :
    TermElabM Expr := do
  let mut value ← elabTermEnsuringType steps[0]! none
  let mut type ← inferType value
  let firstLink ← chainRelation steps[0]! type
  let mut endpoint := firstLink.2.2
  for index in [1:steps.size] do
    let step ← elabTermEnsuringType steps[index]! none
    let stepType ← inferType step
    let (relation, start, finish) ← chainRelation steps[index]! stepType
    unless ← isDefEqGuarded endpoint start do
      withDiagnostic "chain" steps[index]! (some (mkApp2 relation endpoint finish)) do
        throwTypeMismatchError "chain endpoints do not meet" (mkApp2 relation endpoint finish) stepType step
    synthesizeSyntheticMVarsUsingDefault
    let (combined, combinedType) ← withRef steps[index]! <| mkCalcTrans value type step stepType
    value := combined
    type := combinedType
    endpoint ← instantiateMVars finish
  ensureComplete source (← ensureHasType expected? value)

@[term_elab equalityChain]
def elaborateEqualityChain : TermElab := fun source expected? =>
  withDiagnostic "chain" source expected? <| withoutErrToSorry do
    let `(chain { $[$steps:term;]* }) := source | throwUnsupportedSyntax
    let equalityHint ← expected?.mapM fun goal => return ← whnf goal
    if equalityHint.isNone || equalityHint.any (·.isAppOfArity ``Eq 3) then
      let initial ← Term.saveState
      try
        return ← elaborateEqualityLinks source steps expected?
      catch error =>
        if error.isInterrupt then throw error
        let message ← error.toMessageData.toString
        unless diagnosticContains message "chain expects an equality" ||
            diagnosticContains message "Type mismatch" || diagnosticContains message "dsl.type_mismatch" do
          throw error
        initial.restore (restoreInfo := true)
    elaborateRelationLinks source steps expected?

end EqualityCompiler

theorem reverseEquality {element : Sort u} {first second : element}
    (relation : first = second) : second = first :=
  Eq.symm relation

theorem mapEquality {input : Sort u} {output : Sort v} (function : input → output)
    {first second : input} (relation : first = second) : function first = function second :=
  congrArg function relation

theorem combineEqualities {firstInput : Sort u} {secondInput : Sort v} {output : Sort w}
    (function : firstInput → secondInput → output) {firstLeft firstRight : firstInput}
    {secondLeft secondRight : secondInput} (firstRelation : firstLeft = firstRight)
    (secondRelation : secondLeft = secondRight) :
    function firstLeft secondLeft = function firstRight secondRight :=
  Eq.trans (congrArg (fun value => function value secondLeft) firstRelation)
    (congrArg (function firstRight) secondRelation)

/-- Transport a value or proof along an equality in an explicit type or property family. -/
def substitute {element : Sort u} (family : element → Sort v) {first second : element}
    (relation : first = second) (value : family first) : family second :=
  Eq.ndrec (motive := family) value relation

/-- Functions agree when they return the same value for every input. -/
theorem functionEquality {input : Sort u} {output : input → Sort v}
    {first second : (value : input) → output value}
    (pointwise : ∀ value, first value = second value) : first = second :=
  funext pointwise

end FutureProof
