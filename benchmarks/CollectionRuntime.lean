import FutureProof

open FutureProof

namespace CollectionRuntimeBench

fn mix(value : UInt64, remaining : nat) returns(UInt64) decreases structurally(remaining) {
  return match (remaining) {
    case 0 { return value; }
    case Nat.succ(previous) {
      const next = (value ^^^ (value >>> 13)) * 6364136223846793005 + 1442695040888963407;
      return mix(next, previous);
    }
  };
}

set_option futureproof.parallel false in
fn sequentialMap(size : nat, iterations : nat, salt : nat) returns(array[UInt64]) {
  return Array.range(size).map(lambda value: mix(UInt64.ofNat(value + salt), iterations));
}
set_option futureproof.parallel true in
fn parallelMap(size : nat, iterations : nat, salt : nat) returns(array[UInt64]) {
  return Array.range(size).map(lambda value: mix(UInt64.ofNat(value + salt), iterations));
}

set_option futureproof.parallel false in
fn sequentialFilter(size : nat, iterations : nat, salt : nat) returns(array[nat]) {
  return Array.range(size).filter(lambda value:
    (mix(UInt64.ofNat(value + salt), iterations) &&& 1) == 0);
}
set_option futureproof.parallel true in
fn parallelFilter(size : nat, iterations : nat, salt : nat) returns(array[nat]) {
  return Array.range(size).filter(lambda value:
    (mix(UInt64.ofNat(value + salt), iterations) &&& 1) == 0);
}

set_option futureproof.parallel false in
fn sequentialBind(size : nat, iterations : nat, salt : nat) returns(array[UInt64]) {
  return Array.range(size).bind(lambda value: proof {
    const output = mix(UInt64.ofNat(value + salt), iterations);
    return array(output, output + 1);
  });
}
set_option futureproof.parallel true in
fn parallelBind(size : nat, iterations : nat, salt : nat) returns(array[UInt64]) {
  return Array.range(size).bind(lambda value: proof {
    const output = mix(UInt64.ofNat(value + salt), iterations);
    return array(output, output + 1);
  });
}

proof_theorem sameMap(size : nat, iterations : nat, salt : nat)
    returns(sequentialMap(size, iterations, salt) equals parallelMap(size, iterations, salt)) {
  reflexive
}

proof_theorem sameFilter(size : nat, iterations : nat, salt : nat)
    returns(sequentialFilter(size, iterations, salt) equals parallelFilter(size, iterations, salt)) {
  reflexive
}

proof_theorem sameBind(size : nat, iterations : nat, salt : nat)
    returns(sequentialBind(size, iterations, salt) equals parallelBind(size, iterations, salt)) {
  reflexive
}

#check_proof_axioms sameMap
#check_proof_axioms sameFilter
#check_proof_axioms sameBind

@[noinline] def timeOperation {element : Type} [Repr element]
    (label : String) (operation : Nat → Array element) (seed : Nat) : IO Unit := do
  let input ← IO.mkRef seed
  timeit label do
    let supplied ← input.get
    let values := operation supplied
    IO.println s!"{label} output_size={values.size} last={repr values.back?}"

def run : IO Unit := do
  let size := 1024
  let iterations := 30000
  IO.println s!"workload=collection-cpu-callbacks size={size} iterations={iterations} workers=4 grain=256 evaluator=lean-run"
  for round in [0, 1, 2] do
    if round % 2 == 0 then
      timeOperation s!"round={round} map sequential" (fun seed => sequentialMap(size, iterations, seed)) round
      timeOperation s!"round={round} map parallel" (fun seed => parallelMap(size, iterations, seed)) round
      timeOperation s!"round={round} filter sequential" (fun seed => sequentialFilter(size, iterations, seed)) round
      timeOperation s!"round={round} filter parallel" (fun seed => parallelFilter(size, iterations, seed)) round
      timeOperation s!"round={round} bind sequential" (fun seed => sequentialBind(size, iterations, seed)) round
      timeOperation s!"round={round} bind parallel" (fun seed => parallelBind(size, iterations, seed)) round
    else
      timeOperation s!"round={round} bind parallel" (fun seed => parallelBind(size, iterations, seed)) round
      timeOperation s!"round={round} bind sequential" (fun seed => sequentialBind(size, iterations, seed)) round
      timeOperation s!"round={round} filter parallel" (fun seed => parallelFilter(size, iterations, seed)) round
      timeOperation s!"round={round} filter sequential" (fun seed => sequentialFilter(size, iterations, seed)) round
      timeOperation s!"round={round} map parallel" (fun seed => parallelMap(size, iterations, seed)) round
      timeOperation s!"round={round} map sequential" (fun seed => sequentialMap(size, iterations, seed)) round


end CollectionRuntimeBench

def main : IO Unit := CollectionRuntimeBench.run
