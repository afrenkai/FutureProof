module

public import FutureProof.Backend.Recipes.Solvers

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Plan

def splitPair (source : Syntax) (goal : MVarId) : TermElabM (Array MVarId) := goal.withContext do
  let type ← whnf (← goal.getType)
  unless type.isAppOfArity `And 2 || type.isAppOfArity `Iff 2 do
    throwErrorAt source "all expects a conjunction or equivalence"
  let left := type.getAppArgs[0]!
  let right := type.getAppArgs[1]!
  let equivalence := type.isAppOf `Iff
  let leftType := if equivalence then Expr.forallE .anonymous left right .default else left
  let rightType := if equivalence then Expr.forallE .anonymous right left .default else right
  let leftProof ← mkFreshExprSyntheticOpaqueMVar leftType
  let rightProof ← mkFreshExprSyntheticOpaqueMVar rightType
  let constructor := if equivalence then `Iff.intro else `And.intro
  goal.assign (mkAppN (mkConst constructor) #[left, right, leftProof, rightProof])
  return #[leftProof.mvarId!, rightProof.mvarId!]

partial def obligations (source : TSyntax `proofRecipe) (goal : MVarId) :
    TermElabM (Array (MVarId × TSyntax `proofRecipe)) := goal.withContext do
  match source with
  | `(proofRecipe| all { $[$children:proofRecipe;]* }) =>
    withDiagnostic "decompose" source (some (← goal.getType)) do
      let goals ← splitPair source goal
      unless goals.size == children.size do throwErrorAt source "all requires one derivation per subgoal"
      return (← goals.mapIdxM fun index child => obligations children[index]! child).flatten
  | `(proofRecipe| induction { $child:proofRecipe }) =>
    withDiagnostic "decompose" source (some (← goal.getType)) do
      let (input, body) ← goal.intro1P
      let cases ← body.withContext do
        let inputType ← whnf (← input.getType)
        unless inputType.getAppFn.isConst do throwErrorAt source "induction expects an inductive input type"
        let typeName := inputType.getAppFn.constName!
        discard <| getConstInfoInduct typeName
        body.induction input (typeName ++ `rec)
      return (← cases.mapM fun branch => obligations child branch.mvarId).flatten
  | other => return #[(goal, other)]

def solveJobs (branches : Array input) (check : input → TermElabM output)
    (stop : output → Bool := Function.const output false) : TermElabM (Array (Nat × output)) := do
  let split := branches.size > 1 && proofWorkerLimit (← getOptions) > 1
  runJobs (branches.mapIdx fun index branch => (index,
    if split then withOptions (futureproof.maxWorkers.set · 1) (check branch) else check branch)) stop

def attempt (job : TermElabM output) : TermElabM (Except Exception output) := do
  let saved ← Term.saveState
  try return .ok (← job)
  catch error =>
    saved.restore (restoreInfo := true)
    if error.isInterrupt then throw error
    return .error error

set_option linter.unusedVariables false in
partial def proveRecipe (source : TSyntax `proofRecipe) (goal : MVarId) : TermElabM Expr := goal.withContext do
  match source with
  | `(proofRecipe| any { $[$children:proofRecipe;]* }) =>
    let results : Array (Nat × Except Exception Expr) ←
      solveJobs children (fun child => attempt (proveRecipe child goal)) Except.isOk
    if let some (.ok value) := results.back?.map Prod.snd then return value
    if let some (.error error) := (results.find? (fun result => result.1 == 0)).map Prod.snd then throw error
    throwErrorAt source "no derivation succeeded with the supplied proof recipes"
  | `(proofRecipe| all { $[$children:proofRecipe;]* })
  | `(proofRecipe| induction { $child:proofRecipe }) =>
    let branches ← obligations source goal
    let results ← solveJobs branches (fun (childGoal, child) => proveRecipe child childGoal)
    for (index, value) in results do
      let child := branches[index]!.1
      unless ← child.isAssigned do child.assign value
    sealProof (← goal.getType) (← ensureComplete source (mkMVar goal))
  | other => evaluateLeaf other (← parseLeaf other) goal

def elaborate (recipe : TSyntax `proofRecipe) (expected? : Option Expr) : TermElabM Expr :=
  withOptions (futureproof.inspectDraft.set · false) <| withDiagnostic "derive" recipe expected? do
    let started? ← if futureproof.timing.get (← getOptions) then some <$> IO.monoMsNow else pure none
    let some goal := expected? | throwError "derive expects an explicit proposition type"
    let goal ← ensureComplete recipe goal
    unless ← isProp goal do throwError "derive expects a proposition"
    -- Only failed alternatives roll back. A successful recipe can constrain the enclosing signature.
    let value ← proveRecipe recipe (← mkFreshExprSyntheticOpaqueMVar goal).mvarId!
    if let some started := started? then logInfo m!"futureproof derive: {(← IO.monoMsNow) - started} ms"
    ensureComplete recipe value

elab_rules : term <= expected?
  | `(derive { $recipe:proofRecipe }) => elaborate recipe expected?

end FutureProof.Plan
