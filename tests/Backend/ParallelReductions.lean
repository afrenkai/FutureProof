import Repair.DeclarationPlanning

open Lean Elab Term Meta FutureProof
set_option Elab.async false

namespace ParallelReductionTests

fn runningTotals(values : list[nat] = [1, 2, 3]) returns(list[nat]) {
  return values.scan(reducers.nat_sum);
}

fn total(values : list[nat]) returns(nat) { return values.reduce(reducers.nat_sum); }

fn additionReducer() returns(Reducer(nat)) {
  return Reducer(nat)(
    identity = 0,
    combine = lambda first, second: first + second,
    associative = lambda first, second, third: derive { arithmetic [] },
    left_identity = lambda value: derive { arithmetic [] },
    right_identity = lambda value: derive { reflexive });
}

proof_theorem prefixes() returns(runningTotals() equals [0, 1, 3, 6]) { compute }
proof_theorem emptyProduct() returns(([] : list[nat]).reduce(reducers.nat_product) equals 1) { reflexive }
proof_theorem arrayPrefixes() returns(array(1, 2, 3).scan(reducers.nat_sum) equals array(0, 1, 3, 6)) { compute }
proof_theorem vectorPrefixes() returns(vec<1, 2, 3>.scan(reducers.nat_sum) equals vec<0, 1, 3, 6>) { compute }
proof_theorem customSum() returns([1, 2, 3].reduce(additionReducer()) equals 6) { compute }
proof_theorem orderedConcatenation() returns(
    [[1, 2], [3], [4, 5]].reduce(reducers.list_append) equals [1, 2, 3, 4, 5]) { compute }

example (reducer : Reducer element) (values : List element) :
    values.reduce(reducer) = values.foldl reducer.combine reducer.identity := rfl
example (reducer : Reducer element) (values : Array element) :
    values.scan(reducer) = (values.toList.scanl reducer.combine reducer.identity).toArray := rfl
example (reducer : Reducer element) (values : Vector element length) :
    values.scan(reducer).toArray = (values.toArray.toList.scanl reducer.combine reducer.identity).toArray := rfl

run_cmd Command.liftTermElabM do
  for entry in #[
    ((← `([1, 2].reduce(reducers.nat_sum))), `FutureProof.Collections.reduceList),
    ((← `([1, 2].scan(reducers.nat_sum))), `FutureProof.Collections.scanList),
    ((← `(array(1, 2).reduce(reducers.nat_sum))), `FutureProof.Collections.reduceArray),
    ((← `(array(1, 2).scan(reducers.nat_sum))), `FutureProof.Collections.scanArray),
    ((← `(vec<1, 2>.reduce(reducers.nat_sum))), `FutureProof.Collections.reduceVector),
    ((← `(vec<1, 2>.scan(reducers.nat_sum))), `FutureProof.Collections.scanVector)
  ] do
    let value ← withOptions (fun options => futureproof.parallel.set options true) do
      ensureComplete entry.1 (← elabTerm entry.1 none)
    unless (value.find? (fun child => child.isConstOf entry.2)).isSome do
      throwError "a lawful reduction did not receive the parallel implementation"
    let printed ← diagnosticExpression value
    if diagnosticContains printed "Collections." || diagnosticContains printed "minChunkSize" then
      throwError "reduction scheduling leaked into source-language output: {printed}"
    let sequential ← withOptions (fun options => futureproof.parallel.set options false) do
      ensureComplete entry.1 (← elabTerm entry.1 none)
    if (sequential.find? (fun child => child.isConstOf entry.2)).isSome then
      throwError "sequential mode retained a parallel reduction wrapper"

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn scanDraft(values : list[nat]) returns(list[nat]) { return values.scan(hole); }"
  let obligations := draft.nodes.filter (fun node => node.status == .open)
  unless obligations.size == 1 && obligations[0]!.goal == "Reducer(nat)" &&
      obligations[0]!.context.any (fun binding => binding.name == "values" && binding.type == "list[nat]") do
    throwError "a scan reducer hole lost its type or collection context: {draft.render}"
  let lawDraft ← DeclarationPlanningTests.inspectText "fn reducerLaw() returns(Reducer(nat)) {\n  return Reducer(nat)(identity = 0, combine = lambda first, second: first + second,\n    associative = lambda first, second, third: hole,\n    left_identity = lambda value: derive { arithmetic [] },\n    right_identity = lambda value: derive { reflexive });\n}\n"
  let lawObligations := lawDraft.nodes.filter (fun node => node.status == .open)
  unless lawObligations.size == 1 && lawObligations[0]!.path == #[0, 0, 0] &&
      diagnosticContains lawObligations[0]!.goal "first + second" &&
      !diagnosticContains lawObligations[0]!.goal "id(" &&
      !diagnosticContains lawObligations[0]!.goal "lambda" &&
      #["first", "second", "third"].all (fun name => lawObligations[0]!.context.any
        (fun binding => binding.name == name && binding.type == "nat")) do
    throwError "a reducer law hole lost its mathematical goal or captured inputs: {lawDraft.render}"
  DeclarationPlanningTests.rejectsText
    "fn noReducer() returns(nat) { return [1, 2].reduce(lambda first, second: first - second); }"
    `noReducer "dsl.type_mismatch"
  DeclarationPlanningTests.rejectsText
    "fn falseLaw() returns(Reducer(nat)) { return Reducer(nat)(identity = 0, combine = lambda first, second: first - second, associative = lambda first, second, third: derive { reflexive }, left_identity = lambda value: derive { reflexive }, right_identity = lambda value: derive { reflexive }); }"
    `falseLaw "dsl.not_reflexive"

proof_fill
fn repairedScan(values : list[nat]) returns(list[nat]) { return values.scan(hole); }
with { at [0, 0, 0] from reducers.nat_sum; }

proof_fill
fn repairedLaw() returns(Reducer(nat)) {
  return Reducer(nat)(identity = 0, combine = lambda first, second: first + second,
    associative = lambda first, second, third: hole,
    left_identity = lambda value: derive { arithmetic [] },
    right_identity = lambda value: derive { reflexive });
} with { at [0, 0, 0] from derive { arithmetic [] }; }

proof_theorem repairedPrefixes(values : list[nat]) returns(repairedScan(values) equals runningTotals(values)) { reflexive }

def verifyRuntime : IO Unit := do
  for workers in [0, 1, 2, 3, 4] do
    for grain in [0, 1, 256] do
      for size in [0, 1, 7, 513] do
        let execution : Collections.Execution := ⟨workers, grain⟩
        let values := Array.range size
        let expectedTotal := values.foldl Nat.add 0
        let expectedPrefixes := values.toList.scanl Nat.add 0
        unless Collections.reduceArrayRuntime execution values reducers.nat_sum == expectedTotal &&
            Collections.reduceListRuntime execution values.toList reducers.nat_sum == expectedTotal &&
            Collections.scanArrayRuntime execution values reducers.nat_sum == expectedPrefixes.toArray &&
            Collections.scanListRuntime execution values.toList reducers.nat_sum == expectedPrefixes do
          throw (IO.userError "a lawful reduction or scan changed its sequential result")
        let vector : Vector Nat values.size := ⟨values, rfl⟩
        unless Collections.reduceVectorRuntime execution vector reducers.nat_sum == expectedTotal &&
            (Collections.scanVectorRuntime execution vector reducers.nat_sum).toArray == expectedPrefixes.toArray do
          throw (IO.userError "a vector reduction or scan changed its result or length")
        let fragments := (Array.range (min 17 size)).map fun value => [value, value + 1]
        unless Collections.reduceArrayRuntime execution fragments reducers.list_append == fragments.toList.flatten &&
            (Collections.scanArrayRuntime execution fragments reducers.list_append).toList ==
              fragments.toList.scanl List.append [] do
          throw (IO.userError "a noncommutative reduction changed source order")
  unless Collections.reduceArrayRuntime ⟨4, 1⟩ #[2, 3, 4] reducers.nat_product == 24 &&
      Collections.scanArrayRuntime ⟨4, 1⟩ #[-1, 2, -3] reducers.int_sum == #[0, -1, 1, -2] &&
      Collections.reduceArrayRuntime ⟨4, 1⟩ #[-1, 2, -3] reducers.int_product == 6 &&
      Collections.reduceArrayRuntime ⟨4, 1⟩ #[#[1, 2], #[3]] reducers.array_append == #[1, 2, 3] do
    throw (IO.userError "a built-in reducer changed its algebra")

#eval verifyRuntime

@[noinline] unsafe def monitoredAdd (first second : IO.Ref Nat) (left right : Nat) : Nat :=
  let outcome := unsafeIO do
    if right == 1 || right == 2 then
      let arrived := if right == 1 then first else second
      let sibling := if right == 1 then second else first
      let phase := (← arrived.get) + 1
      arrived.set phase
      let started ← IO.monoMsNow
      while (← sibling.get) < phase do
        if (← IO.monoMsNow) - started > 5000 then
          throw (IO.userError "reduction chunks or prefix adjustments did not overlap")
        IO.sleep 1
    return left + right
  match outcome with
  | .ok value => value
  | .error problem => panic! s!"{problem}"

set_option linter.unusedVariables false in
@[noinline, implemented_by monitoredAdd]
def observedAdd (first second : IO.Ref Nat) (left right : Nat) : Nat := left + right

def observedReducer (first second : IO.Ref Nat) : Reducer Nat := {
  identity := 0
  combine := observedAdd first second
  associative := by intros left middle right; exact Nat.add_assoc left middle right
  left_identity := by intro value; exact Nat.zero_add value
  right_identity := by intro value; exact Nat.add_zero value
}

set_option futureproof.parallel true in
set_option futureproof.maxWorkers 4 in
set_option futureproof.collectionMinChunkSize 1 in
def verifyOverlap : IO Unit := do
  for scan in [false, true] do
    for useList in [false, true] do
      let first ← IO.mkRef 0
      let second ← IO.mkRef 0
      let inputs ← IO.mkRef #[10, 40, 1, 4, 20, 80, 2, 8]
      let values ← inputs.get
      let reducer := observedReducer first second
      if scan then
        let result := if useList then values.toList.scan(reducer) else (values.scan(reducer)).toList
        unless result == [0, 10, 50, 51, 55, 75, 155, 157, 165] && (← first.get) == 2 && (← second.get) == 2 do
          throw (IO.userError "both scan phases must overlap and retain their outputs")
      else
        let result := if useList then values.toList.reduce(reducer) else values.reduce(reducer)
        unless result == 165 && (← first.get) == 1 && (← second.get) == 1 do
          throw (IO.userError "reduction chunks must overlap and retain their output")

#eval verifyOverlap

#check_proof_axioms prefixes
#check_proof_axioms emptyProduct
#check_proof_axioms arrayPrefixes
#check_proof_axioms vectorPrefixes
#check_proof_axioms customSum
#check_proof_axioms orderedConcatenation
#check_proof_axioms repairedScan
#check_proof_axioms repairedLaw
#check_proof_axioms repairedPrefixes
#check_proof_axioms Collections.reduceChunks_eq
#check_proof_axioms Collections.reduceTree_eq
#check_proof_axioms Collections.buildScanPlan_total
#check_proof_axioms Collections.renderScanPlan_eq
#check_proof_axioms Collections.renderScanRoot_eq
#check_proof_axioms Collections.shiftPrefixes_eq_runtime
#check_proof_axioms Collections.scanTree_eq
#check_proof_axioms Collections.reduceArray_eq_runtime
#check_proof_axioms Collections.scanArray_eq_runtime
#check_proof_axioms Collections.reduceList_eq_runtime
#check_proof_axioms Collections.scanList_eq_runtime
#check_proof_axioms Collections.reduceVector_eq_runtime
#check_proof_axioms Collections.scanVector_eq_runtime

end ParallelReductionTests
