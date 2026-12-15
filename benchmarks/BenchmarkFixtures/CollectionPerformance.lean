import FutureProof

open FutureProof Lean

namespace CollectionPerformance

set_option linter.unusedVariables false

fn mix(value : UInt64, remaining : nat) returns(UInt64) decreases structurally(remaining) {
  return match (remaining) {
    case 0 { return value; }
    case Nat.succ(previous) {
      const next = (value ^^^ (value >>> 13)) * 6364136223846793005 + 1442695040888963407;
      return mix(next, previous);
    }
  };
}

fn expand(value : nat, iterations : nat) returns(array[UInt64]) {
  const output = mix(UInt64.ofNat(value), iterations);
  return if ((output &&& 3) == 0) { return array(); } else { return array(output, output + 1, output + 2); };
}

fn expandList(value : nat, iterations : nat) returns(list[UInt64]) {
  const output = mix(UInt64.ofNat(value), iterations);
  return if ((output &&& 3) == 0) { return []; } else { return [output, output + 1, output + 2]; };
}

namespace Native

def mapArray (values : Array Nat) (iterations : Nat) : Array UInt64 :=
  values.map (fun value => mix value.toUInt64 iterations)
def filterArray (values : Array Nat) (iterations : Nat) : Array Nat :=
  values.filter (fun value => (mix value.toUInt64 iterations &&& 1) == 0)
def flattenArray (values : Array Nat) (iterations : Nat) : Array UInt64 :=
  values.flatMap (fun value => expand value iterations)
def mapList (values : List Nat) (iterations : Nat) : List UInt64 :=
  values.map (fun value => mix value.toUInt64 iterations)
def filterList (values : List Nat) (iterations : Nat) : List Nat :=
  values.filter (fun value => (mix value.toUInt64 iterations &&& 1) == 0)
def flattenList (values : List Nat) (iterations : Nat) : List UInt64 :=
  values.flatMap (fun value => expandList value iterations)
def reduceArray (values : Array Nat) : Nat := values.foldl Nat.add 0
def scanArray (values : Array Nat) : Array Nat := (values.toList.scanl Nat.add 0).toArray

end Native

namespace Sequential
set_option futureproof.parallel false
set_option futureproof.maxWorkers 4
set_option futureproof.collectionMinChunkSize 256

fn mapArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapArrayExact(values : array[nat], iterations : nat)
    returns(mapArray(values, iterations) equals Native.mapArray(values, iterations)) { reflexive }
#check_proof_axioms mapArrayExact

fn filterArray(values : array[nat], iterations : nat) returns(array[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterArrayExact(values : array[nat], iterations : nat)
    returns(filterArray(values, iterations) equals Native.filterArray(values, iterations)) { reflexive }
#check_proof_axioms filterArrayExact

fn flattenArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.flatMap(lambda value: expand(value, iterations));
}

proof_theorem flattenArrayExact(values : array[nat], iterations : nat)
    returns(flattenArray(values, iterations) equals Native.flattenArray(values, iterations)) { reflexive }
#check_proof_axioms flattenArrayExact

fn mapList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapListExact(values : list[nat], iterations : nat)
    returns(mapList(values, iterations) equals Native.mapList(values, iterations)) { reflexive }
#check_proof_axioms mapListExact

fn filterList(values : list[nat], iterations : nat) returns(list[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterListExact(values : list[nat], iterations : nat)
    returns(filterList(values, iterations) equals Native.filterList(values, iterations)) { reflexive }
#check_proof_axioms filterListExact

fn flattenList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.flatMap(lambda value: expandList(value, iterations));
}

proof_theorem flattenListExact(values : list[nat], iterations : nat)
    returns(flattenList(values, iterations) equals Native.flattenList(values, iterations)) { reflexive }
#check_proof_axioms flattenListExact

fn reduceArray(values : array[nat]) returns(nat) {
  return values.reduce(reducers.nat_sum);
}

proof_theorem reduceArrayExact(values : array[nat])
    returns(reduceArray(values) equals Native.reduceArray(values)) { reflexive }
#check_proof_axioms reduceArrayExact

fn scanArray(values : array[nat]) returns(array[nat]) {
  return values.scan(reducers.nat_sum);
}

proof_theorem scanArrayExact(values : array[nat])
    returns(scanArray(values) equals Native.scanArray(values)) { reflexive }
#check_proof_axioms scanArrayExact

end Sequential

namespace Parallel256
set_option futureproof.parallel true
set_option futureproof.maxWorkers 4
set_option futureproof.collectionMinChunkSize 256

fn mapArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapArrayExact(values : array[nat], iterations : nat)
    returns(mapArray(values, iterations) equals Native.mapArray(values, iterations)) { reflexive }
#check_proof_axioms mapArrayExact

fn filterArray(values : array[nat], iterations : nat) returns(array[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterArrayExact(values : array[nat], iterations : nat)
    returns(filterArray(values, iterations) equals Native.filterArray(values, iterations)) { reflexive }
#check_proof_axioms filterArrayExact

fn flattenArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.flatMap(lambda value: expand(value, iterations));
}

proof_theorem flattenArrayExact(values : array[nat], iterations : nat)
    returns(flattenArray(values, iterations) equals Native.flattenArray(values, iterations)) { reflexive }
#check_proof_axioms flattenArrayExact

fn mapList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapListExact(values : list[nat], iterations : nat)
    returns(mapList(values, iterations) equals Native.mapList(values, iterations)) { reflexive }
#check_proof_axioms mapListExact

fn filterList(values : list[nat], iterations : nat) returns(list[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterListExact(values : list[nat], iterations : nat)
    returns(filterList(values, iterations) equals Native.filterList(values, iterations)) { reflexive }
#check_proof_axioms filterListExact

fn flattenList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.flatMap(lambda value: expandList(value, iterations));
}

proof_theorem flattenListExact(values : list[nat], iterations : nat)
    returns(flattenList(values, iterations) equals Native.flattenList(values, iterations)) { reflexive }
#check_proof_axioms flattenListExact

fn reduceArray(values : array[nat]) returns(nat) {
  return values.reduce(reducers.nat_sum);
}

proof_theorem reduceArrayExact(values : array[nat])
    returns(reduceArray(values) equals Native.reduceArray(values)) { reflexive }
#check_proof_axioms reduceArrayExact

fn scanArray(values : array[nat]) returns(array[nat]) {
  return values.scan(reducers.nat_sum);
}

proof_theorem scanArrayExact(values : array[nat])
    returns(scanArray(values) equals Native.scanArray(values)) { reflexive }
#check_proof_axioms scanArrayExact

end Parallel256

namespace Parallel4096
set_option futureproof.parallel true
set_option futureproof.maxWorkers 4
set_option futureproof.collectionMinChunkSize 4096

fn mapArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapArrayExact(values : array[nat], iterations : nat)
    returns(mapArray(values, iterations) equals Native.mapArray(values, iterations)) { reflexive }
#check_proof_axioms mapArrayExact

fn filterArray(values : array[nat], iterations : nat) returns(array[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterArrayExact(values : array[nat], iterations : nat)
    returns(filterArray(values, iterations) equals Native.filterArray(values, iterations)) { reflexive }
#check_proof_axioms filterArrayExact

fn flattenArray(values : array[nat], iterations : nat) returns(array[UInt64]) {
  return values.flatMap(lambda value: expand(value, iterations));
}

proof_theorem flattenArrayExact(values : array[nat], iterations : nat)
    returns(flattenArray(values, iterations) equals Native.flattenArray(values, iterations)) { reflexive }
#check_proof_axioms flattenArrayExact

fn mapList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.map(lambda value: mix(UInt64.ofNat(value), iterations));
}

proof_theorem mapListExact(values : list[nat], iterations : nat)
    returns(mapList(values, iterations) equals Native.mapList(values, iterations)) { reflexive }
#check_proof_axioms mapListExact

fn filterList(values : list[nat], iterations : nat) returns(list[nat]) {
  return values.filter(lambda value: (mix(UInt64.ofNat(value), iterations) &&& 1) == 0);
}

proof_theorem filterListExact(values : list[nat], iterations : nat)
    returns(filterList(values, iterations) equals Native.filterList(values, iterations)) { reflexive }
#check_proof_axioms filterListExact

fn flattenList(values : list[nat], iterations : nat) returns(list[UInt64]) {
  return values.flatMap(lambda value: expandList(value, iterations));
}

proof_theorem flattenListExact(values : list[nat], iterations : nat)
    returns(flattenList(values, iterations) equals Native.flattenList(values, iterations)) { reflexive }
#check_proof_axioms flattenListExact

fn reduceArray(values : array[nat]) returns(nat) {
  return values.reduce(reducers.nat_sum);
}

proof_theorem reduceArrayExact(values : array[nat])
    returns(reduceArray(values) equals Native.reduceArray(values)) { reflexive }
#check_proof_axioms reduceArrayExact

fn scanArray(values : array[nat]) returns(array[nat]) {
  return values.scan(reducers.nat_sum);
}

proof_theorem scanArrayExact(values : array[nat])
    returns(scanArray(values) equals Native.scanArray(values)) { reflexive }
#check_proof_axioms scanArrayExact

end Parallel4096

@[noinline] def mapArrayFor (mode : String) : Array Nat → Nat → Array UInt64 :=
  match mode with
  | "native" => Native.mapArray
  | "sequential" => Sequential.mapArray
  | "parallel256" => Parallel256.mapArray
  | "parallel4096" => Parallel4096.mapArray
  | other => Native.mapArray

@[noinline] def filterArrayFor (mode : String) : Array Nat → Nat → Array Nat :=
  match mode with
  | "native" => Native.filterArray
  | "sequential" => Sequential.filterArray
  | "parallel256" => Parallel256.filterArray
  | "parallel4096" => Parallel4096.filterArray
  | other => Native.filterArray

@[noinline] def flattenArrayFor (mode : String) : Array Nat → Nat → Array UInt64 :=
  match mode with
  | "native" => Native.flattenArray
  | "sequential" => Sequential.flattenArray
  | "parallel256" => Parallel256.flattenArray
  | "parallel4096" => Parallel4096.flattenArray
  | other => Native.flattenArray

@[noinline] def mapListFor (mode : String) : List Nat → Nat → List UInt64 :=
  match mode with
  | "native" => Native.mapList
  | "sequential" => Sequential.mapList
  | "parallel256" => Parallel256.mapList
  | "parallel4096" => Parallel4096.mapList
  | other => Native.mapList

@[noinline] def filterListFor (mode : String) : List Nat → Nat → List Nat :=
  match mode with
  | "native" => Native.filterList
  | "sequential" => Sequential.filterList
  | "parallel256" => Parallel256.filterList
  | "parallel4096" => Parallel4096.filterList
  | other => Native.filterList

@[noinline] def flattenListFor (mode : String) : List Nat → Nat → List UInt64 :=
  match mode with
  | "native" => Native.flattenList
  | "sequential" => Sequential.flattenList
  | "parallel256" => Parallel256.flattenList
  | "parallel4096" => Parallel4096.flattenList
  | other => Native.flattenList

@[noinline] def reduceArrayFor (mode : String) : Array Nat → Nat :=
  match mode with
  | "native" => Native.reduceArray
  | "sequential" => Sequential.reduceArray
  | "parallel256" => Parallel256.reduceArray
  | "parallel4096" => Parallel4096.reduceArray
  | other => Native.reduceArray

@[noinline] def scanArrayFor (mode : String) : Array Nat → Array Nat :=
  match mode with
  | "native" => Native.scanArray
  | "sequential" => Sequential.scanArray
  | "parallel256" => Parallel256.scanArray
  | "parallel4096" => Parallel4096.scanArray
  | other => Native.scanArray

structure Workload where
  id : String
  family : String
  size : Nat
  iterations : Nat
  compiledRepetitions : Nat
  evaluatorRepetitions : Nat
  deriving FromJson

set_option linter.unusedVariables false in
@[noinline] def timeChecked {inputType resultType : Type} [BEq resultType]
    (workload : Workload) (operation scope mode : String) (repetitions : Nat)
    (supplied : IO.Ref inputType) (reference : resultType) (candidate : inputType → resultType)
    (outputSize : resultType → Nat) : IO Unit := do
  let lastOutput ← IO.mkRef reference
  let started ← IO.monoNanosNow
  for repetition in [:repetitions] do
    let values ← supplied.get
    lastOutput.set (candidate values)
  let stopped ← IO.monoNanosNow
  let result ← lastOutput.get
  unless result == reference do
    throw (IO.userError s!"incorrect result: {workload.id}: {mode}: {operation}")
  let report := Json.mkObj [
    ("case", toJson workload.id), ("operation", toJson operation),
    ("scope", toJson scope), ("mode", toJson mode),
    ("repetitions", toJson repetitions), ("nanoseconds", toJson s!"{stopped - started}"),
    ("outputSize", toJson (outputSize result)), ("checked", toJson true)]
  IO.println ("FUTUREPROOF_COLLECTION " ++ report.compress)

def runCase (workload : Workload) (scope mode : String) (seed : Nat) : IO Unit := do
  let repetitions := if scope == "compiled" then workload.compiledRepetitions else workload.evaluatorRepetitions
  if repetitions == 0 then throw (IO.userError "repetitions must be positive")
  let values := (Array.range workload.size).map (fun value => value + seed)
  if workload.family == "array" then
    let supplied ← IO.mkRef values
    let mapped := mapArrayFor mode
    let filtered := filterArrayFor mode
    let flattened := flattenArrayFor mode
    timeChecked workload "map" scope mode repetitions supplied
      (Native.mapArray values workload.iterations)
      (fun input => mapped input workload.iterations) Array.size
    timeChecked workload "filter" scope mode repetitions supplied
      (Native.filterArray values workload.iterations)
      (fun input => filtered input workload.iterations) Array.size
    timeChecked workload "flatten" scope mode repetitions supplied
      (Native.flattenArray values workload.iterations)
      (fun input => flattened input workload.iterations) Array.size
  else if workload.family == "list" then
    let entries := values.toList
    let supplied ← IO.mkRef entries
    let mapped := mapListFor mode
    let filtered := filterListFor mode
    let flattened := flattenListFor mode
    timeChecked workload "map" scope mode repetitions supplied
      (Native.mapList entries workload.iterations)
      (fun input => mapped input workload.iterations) List.length
    timeChecked workload "filter" scope mode repetitions supplied
      (Native.filterList entries workload.iterations)
      (fun input => filtered input workload.iterations) List.length
    timeChecked workload "flatten" scope mode repetitions supplied
      (Native.flattenList entries workload.iterations)
      (fun input => flattened input workload.iterations) List.length
  else if workload.family == "fold" then
    let supplied ← IO.mkRef values
    timeChecked workload "reduce" scope mode repetitions supplied
      (Native.reduceArray values) (reduceArrayFor mode) (fun value => 1)
    timeChecked workload "scan" scope mode repetitions supplied
      (Native.scanArray values) (scanArrayFor mode) Array.size
  else throw (IO.userError s!"unknown workload family: {workload.family}")

def run (arguments : List String) : IO Unit := do
  match arguments with
  | [mode, scope, protocolPath, seedText] =>
    unless ["native", "sequential", "parallel256", "parallel4096"].contains mode do
      throw (IO.userError s!"unknown mode: {mode}")
    unless ["compiled", "evaluator"].contains scope do
      throw (IO.userError s!"unknown scope: {scope}")
    let some seed := seedText.toNat? | throw (IO.userError "seed must be a natural number")
    let protocol ← IO.ofExcept (Json.parse (← IO.FS.readFile protocolPath))
    let workloads ← IO.ofExcept (protocol.getObjValAs? (Array Workload) "cases")
    for workload in workloads do runCase workload scope mode seed
  | other => throw (IO.userError "expected MODE SCOPE PROTOCOL SEED")

#check_proof_axioms FutureProof.Collections.mapArray_eq_runtime
#check_proof_axioms FutureProof.Collections.filterArray_eq_runtime
#check_proof_axioms FutureProof.Collections.flatMapArray_eq_runtime
#check_proof_axioms FutureProof.Collections.mapList_eq_runtime
#check_proof_axioms FutureProof.Collections.filterList_eq_runtime
#check_proof_axioms FutureProof.Collections.flatMapList_eq_runtime
#check_proof_axioms FutureProof.Collections.reduceArray_eq_runtime
#check_proof_axioms FutureProof.Collections.scanArray_eq_runtime
#check_proof_axioms FutureProof.Collections.shiftPrefixes_eq_runtime

end CollectionPerformance

def main (arguments : List String) : IO Unit := CollectionPerformance.run arguments
