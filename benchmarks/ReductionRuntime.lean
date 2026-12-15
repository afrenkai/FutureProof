import FutureProof

open FutureProof
set_option futureproof.collectionMinChunkSize 256

namespace ReductionRuntimeBench

set_option futureproof.parallel false in
fn sequentialTotal(values : array[nat]) returns(array[nat]) {
  return array(values.reduce(reducers.nat_sum));
}

set_option futureproof.parallel true in
set_option futureproof.maxWorkers 4 in
fn parallelTotal(values : array[nat]) returns(array[nat]) {
  return array(values.reduce(reducers.nat_sum));
}

set_option futureproof.parallel false in
fn sequentialPrefixes(values : array[nat]) returns(array[nat]) {
  return values.scan(reducers.nat_sum);
}

set_option futureproof.parallel true in
set_option futureproof.maxWorkers 4 in
fn parallelPrefixes(values : array[nat]) returns(array[nat]) {
  return values.scan(reducers.nat_sum);
}

proof_theorem sameTotal(values : array[nat]) returns(sequentialTotal(values) equals parallelTotal(values)) { reflexive }
proof_theorem samePrefixes(values : array[nat]) returns(sequentialPrefixes(values) equals parallelPrefixes(values)) { reflexive }
#check_proof_axioms sameTotal
#check_proof_axioms samePrefixes

def timeOperation (label : String) (input : IO.Ref (Array Nat))
    (operation : Array Nat → Array Nat) : IO Unit :=
  timeit label do
    for iteration in [:4] do
      let values ← input.get
      let output := operation values
      let first := output[0]?
      let last := output.back?
      IO.println s!"iteration={iteration} size={output.size} first={first} last={last}"

def run : IO Unit := do
  let input ← IO.mkRef (Array.range 1048576)
  IO.println "Lean4.35 --run; 1048576 natural inputs; 4 repetitions; 4 workers; grain256; 3 alternating rounds"
  for round in [:3] do
    if round % 2 == 0 then
      timeOperation s!"reduce sequential round{round}" input sequentialTotal
      timeOperation s!"reduce parallel round{round}" input parallelTotal
      timeOperation s!"scan sequential round{round}" input sequentialPrefixes
      timeOperation s!"scan parallel round{round}" input parallelPrefixes
    else
      timeOperation s!"scan parallel round{round}" input parallelPrefixes
      timeOperation s!"scan sequential round{round}" input sequentialPrefixes
      timeOperation s!"reduce parallel round{round}" input parallelTotal
      timeOperation s!"reduce sequential round{round}" input sequentialTotal

end ReductionRuntimeBench

def main : IO Unit := ReductionRuntimeBench.run
