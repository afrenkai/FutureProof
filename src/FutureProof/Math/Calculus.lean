module

public import FutureProof.Math.Real
public meta import FutureProof.Math.Backend

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Calculus

partial def discharge (goal : MVarId) (facts : Array Expr) (depth : Nat) : TermElabM Unit := do
  Core.checkInterrupted
  if ← goal.isAssigned then return
  if depth == 0 then throwError "differentiation assumptions are incomplete"
  for fact in facts do
    let saved ← Term.saveState
    try
      let children ← withTransparency .default <| goal.apply fact
      for child in children do discharge child facts (depth - 1)
      return
    catch error =>
      saved.restore (restoreInfo := true)
      if error.isInterrupt then throw error
  try
    withTransparency .default goal.assumption
  catch error =>
    if error.isInterrupt then throw error
    throwError "differentiation assumptions are incomplete"

def proveDerivative (goal : MVarId) (facts : Array Expr) : TermElabM Unit := do
  let facts := facts ++ #[← mkConstWithFreshMVarLevels ``ne_of_gt,
    ← mkConstWithFreshMVarLevels ``ne_of_lt]
  let rules := #[``secondProductRule, ``secondLogRule, ``positiveLogRule,
    ``deriv_fun_mul, ``deriv_fun_add, ``deriv_fun_sub, ``deriv_fun_div,
    ``deriv_const, ``deriv_id]
  for rule in rules do
    let saved ← Term.saveState
    try
      let children ← withTransparency .default <| goal.apply (← mkConstWithFreshMVarLevels rule)
      for child in children do discharge child facts 8
      return
    catch error =>
      saved.restore (restoreInfo := true)
      if error.isInterrupt then throw error
  discharge goal facts 8

end FutureProof.Calculus

namespace FutureProof

syntax (name := differentiationProof) dslSyntax("differentiate " "[" term,* "]") : term

@[term_elab differentiationProof]
def elaborateDifferentiation : TermElab := fun source expected? =>
  withDiagnostic "differentiate" source expected? <| withoutErrToSorry <| Core.withCurrHeartbeats <|
      withOptions (fun options => maxHeartbeats.set options (futureproof.searchHeartbeats.get options)) do
    let `(differentiate [$arguments:term,*]) := source | throwUnsupportedSyntax
    let some expected := expected? | throwErrorAt source "differentiate expects an explicit proposition"
    let expected ← ensureComplete source expected
    unless ← isProp expected do throwErrorAt source "differentiate expects a proposition"
    let before := (← getThe Core.State).snapshotTasks.size
    let facts ← arguments.getElems.mapM fun argument => do
      let value ← ensureComplete argument (← elabTermEnsuringType argument none)
      unless ← isProp (← inferType value) do
        throwErrorAt argument "differentiate arguments must be proof facts"
      return value
    let root ← mkFreshExprSyntheticOpaqueMVar expected
    let normalized ← Plan.prepareRewriteGoal root.mvarId!
    Calculus.proveDerivative normalized facts
    let value ← ensureComplete source root
    Plan.validateSnapshots before
    withOptions (fun options => Elab.async.set options false) do
      check value
      mkAuxTheorem expected value (zetaDelta := true) (cache := false)

end FutureProof

