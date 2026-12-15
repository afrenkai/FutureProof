import FutureProof

open Lean Elab Term Meta Tactic

namespace ProofHoleBench

partial def splitConjunction (goal : MVarId) : TermElabM (List MVarId) := goal.withContext do
  let type ← whnf (← goal.getType)
  unless type.isAppOf `And do return [goal]
  let children ← Tactic.run goal <| withoutRecover <| evalTactic (← `(tactic| constructor))
  return (← children.mapM splitConjunction).flatten

def checkNativeHoles (sources : Array Term) (goal : Expr) : TermElabM Expr := do
  discard <| IO.wait (← getEnv).checked
  let started ← IO.monoMsNow
  let initial ← Term.saveState
  let root ← mkFreshExprSyntheticOpaqueMVar goal
  let holes ← splitConjunction root.mvarId!
  unless holes.length == sources.size do
    throwError "expected {holes.length} hole solutions, received {sources.size}"
  let results ← FutureProof.runJobs (holes.toArray.mapIdx fun index subgoal =>
    (index, FutureProof.Plan.evaluateLeaf sources[index]! { kind := .exactTerm, terms := #[sources[index]!] } subgoal))
  for (index, value) in results do
    let subgoal := holes[index]!
    unless ← subgoal.isAssigned do subgoal.assign value
  let value ← FutureProof.ensureComplete (← getRef) root
  let core ← getThe Core.State
  initial.restore (restoreInfo := true)
  liftM (set core : CoreM Unit)
  let value ← FutureProof.Plan.sealProof goal value
  if futureproof.timing.get (← getOptions) then
    logInfo m!"native holes: {(← IO.monoMsNow) - started} ms; {holes.length} solved"
  return value

syntax (name := nativeHoleReplay) "native_holes" "[" term,* "]" : term

elab_rules : term <= goal
  | `(native_holes [$sources:term,*]) => do
    unless ← isProp goal do throwError "native_holes expects a proposition"
    checkNativeHoles sources.getElems goal

end ProofHoleBench
