import FutureProof

open Lean Elab Term Meta FutureProof

namespace ParallelCollectionTests

universe inputLevel outputLevel

example {input : Type inputLevel} {output : Type outputLevel}
    (callback : input → output) (values : List input) :
    values.map(callback) = List.map callback values := rfl

example {input : Type inputLevel} {output : Type outputLevel}
    (callback : input → output) (values : Array input) :
    values.map(callback) = Array.map callback values := rfl

example {input : Type inputLevel} {output : Type outputLevel} {length : Nat}
    (callback : input → output) (values : Vector input length) :
    values.map(callback) = Vector.map callback values := rfl

example {input : Type inputLevel} {output : Type outputLevel}
    (callback : input → List output) (values : List input) :
    values.bind(callback) = List.flatMap callback values := rfl

fn mapped(values : list[nat]) returns(list[nat]) {
  return values.map(lambda value: value + 1);
}
fn filtered(values : list[nat]) returns(list[nat]) {
  return values.filter(lambda value: value > 1);
}
fn bound(values : list[nat]) returns(list[nat]) {
  return values.bind(lambda value: [value, value + 1]);
}
fn selected(values : list[nat]) returns(list[nat]) {
  return [value + 1 for value in values if value > 1];
}
fn aliased(values : list[nat]) returns(list[nat]) {
  const transform : fn(fn(nat) returns(nat), list[nat]) returns(list[nat]) from List.map;
  return transform(lambda value: value + 1, values);
}
fn callbacks() returns(nat) {
  const functions = [1, 2].map(lambda value: lambda (amount : nat = 7): value + amount);
  return functions[0]() + functions[1](amount = 3);
}

example (values : List Nat) : mapped(values) = values.map (fun value => value + 1) := rfl
example (values : List Nat) : filtered(values) = values.filter (fun value => value > 1) := rfl
example (values : List Nat) : bound(values) = values.flatMap (fun value => [value, value + 1]) := rfl
example : selected([0, 1, 2, 3]) = [3, 4] := rfl
example : aliased([1, 2]) = [2, 3] := rfl
example : callbacks() = 13 := rfl
example : #[1, 2].bind(lambda value: #[value, value + 1]) = #[1, 2, 2, 3] := rfl
proof_theorem vectorMapValue() returns(
    (vec<1, 2> : vec<nat, 2>).map(lambda value: value + 1) equals (vec<2, 3> : vec<nat, 2>)) {
  compute
}

example (values : Vector Nat length) :
    values.map(lambda value: value + 1) = Vector.map (fun value => value + 1) values := rfl

run_cmd Command.liftTermElabM <| withOptions (fun options => futureproof.parallel.set options true) do
  for entry in #[
    ((← `([1, 2].map(lambda value: value + 1))), `FutureProof.Collections.mapList),
    ((← `([value + 1 for value in [1, 2]])), `FutureProof.Collections.mapList),
    ((← `([value + 1 for value in [1, 2] if value > 1])), `FutureProof.Collections.filterMapList),
    ((← `([1, 2].bind(lambda value: [value]))), `FutureProof.Collections.bindList),
    ((← `(#[1, 2].map(lambda value: value + 1))), `FutureProof.Collections.mapArray),
    ((← `(#[1, 2].filter(lambda value: value > 1))), `FutureProof.Collections.filterArray),
    ((← `(vec<1, 2>.map(lambda value: value + 1))), `FutureProof.Collections.mapVector)
  ] do
    let value ← FutureProof.ensureComplete entry.1 (← elabTerm entry.1 none)
    unless (value.find? (fun child => child.isConstOf entry.2)).isSome do
      throwError "collection operation did not lower: {entry.2}; head {value.getAppFn.constName!}"
    let printed ← FutureProof.diagnosticExpression value
    if FutureProof.diagnosticContains printed "Collections." || FutureProof.diagnosticContains printed "minChunkSize" then
      throwError "internal scheduling details leaked into a diagnostic: {printed}"
    let sequential ← withOptions (fun options => futureproof.parallel.set options false) do
      FutureProof.ensureComplete entry.1 (← elabTerm entry.1 none)
    if (sequential.find? (fun child => child.isConstOf entry.2)).isSome then
      throwError "sequential mode still inserted a parallel collection wrapper"
  for source in #[
    (← `(some(2).map(lambda value: value + 1))),
    (← `(some(2).bind(lambda value: some(value + 1)))),
    (← `((pure(2) : io[nat]).bind(lambda value: pure(value + 1))))
  ] do
    let value ← FutureProof.ensureComplete source (← elabTerm source none)
    if (value.find? (fun child => child.isConst && child.constName!.toString.startsWith "FutureProof.Collections.")).isSome then
      throwError "a dependent effect was rewritten as independent collection work"

#eval (do
  for workers in [0, 1, 2, 3, 4] do
    for grain in [0, 1, 256] do
      for size in [0, 1, 17, 1025] do
        let execution : Collections.Execution := ⟨workers, grain⟩
        let values := Array.range size
        let predicate := fun value => value % 3 == 1
        let optional := fun value => if predicate value then some (value + 7) else none
        unless Collections.mapArrayRuntime execution (fun value => value + 1) values ==
            values.map (fun value => value + 1) do
          throw (IO.userError "parallel map changed an output")
        unless Collections.filterArrayRuntime execution predicate values ==
            values.filter predicate do
          throw (IO.userError "parallel filter changed order or membership")
        unless Collections.filterMapArrayRuntime execution optional values ==
            values.filterMap optional do
          throw (IO.userError "parallel filterMap changed an output")
        unless Collections.flatMapListRuntime execution (fun value => [value, value + 1]) values.toList ==
            values.toList.flatMap (fun value => [value, value + 1]) do
          throw (IO.userError "parallel bind changed flattened order")
  let clipped : Collections.Execution := ⟨4, 1⟩
  unless Collections.filterArrayRuntime clipped (fun value => value > 1) #[0, 1, 2, 3] 1 3 == #[2] do
    throw (IO.userError "an explicit array range changed")
  : IO Unit)

@[noinline] unsafe def observe (first second : IO.Ref Bool) (value : Nat) : Except IO.Error Nat :=
  unsafeIO do
    let arrived := if value == 0 then first else second
    let sibling := if value == 0 then second else first
    arrived.set true
    let started ← IO.monoMsNow
    while !(← sibling.get) do
      if (← IO.monoMsNow) - started > 5000 then
        throw (IO.userError "independent collection chunk did not start")
      IO.sleep 1
    return value

set_option linter.unusedVariables false in
set_option futureproof.parallel true in
set_option futureproof.maxWorkers 2 in
set_option futureproof.collectionMinChunkSize 1 in
unsafe def verifyConcurrentOperations : IO Unit := do
  let first ← IO.mkRef false
  let second ← IO.mkRef false
  let mapped := [0, 1].map(lambda value: observe(first, second, value))
  for result in mapped do
    match result with
    | .ok value => unless value < 2 do throw (IO.userError "invalid observed value")
    | .error problem => throw problem
  first.set false
  second.set false
  let filtered := [0, 1].filter(lambda value: (observe(first, second, value)).isOk)
  unless filtered == [0, 1] do throw (IO.userError "filter chunks did not overlap")
  first.set false
  second.set false
  let bound := [0, 1].bind(lambda value:
    match (observe(first, second, value)) {
      case success(item) { return [item]; }
      case Except.error(reason) { return []; }
    })
  unless bound == [0, 1] do throw (IO.userError "bind chunks did not overlap")

#eval verifyConcurrentOperations

#check_proof_axioms vectorMapValue
#check_proof_axioms Collections.transform_eq
#check_proof_axioms Collections.mapArray_eq_runtime
#check_proof_axioms Collections.filterArray_eq_runtime
#check_proof_axioms Collections.filterMapArray_eq_runtime
#check_proof_axioms Collections.flatMapArray_eq_runtime
#check_proof_axioms Collections.mapList_eq_runtime
#check_proof_axioms Collections.filterList_eq_runtime
#check_proof_axioms Collections.filterMapList_eq_runtime
#check_proof_axioms Collections.flatMapList_eq_runtime
#check_proof_axioms Collections.mapVector_eq_runtime
#check_proof_axioms Collections.bindList_eq_runtime
#check_proof_axioms Collections.bindArray_eq_runtime

end ParallelCollectionTests

