import FutureProof

open FutureProof

namespace Walk

@[noinline] def endpoint (seed : UInt64) (steps : Nat) : Int := Id.run do
  let mut stream := seed
  let mut position : Int := 0
  let mut remaining := steps
  while remaining > 0 do
    remaining := remaining - 1
    stream := stream * 6364136223846793005 + 1442695040888963407
    position := if stream >>> 63 == 0 then position - 1 else position + 1
  return position

def native (seeds : Array UInt64) (steps : Nat) : Array Int :=
  seeds.map fun seed => endpoint seed steps

def nativeTasks (seeds : Array UInt64) (steps : Nat) : Array Int := Id.run do
  let boundary := fun part => seeds.size * part / 4
  let chunk := fun part => native (seeds.extract (boundary part) (boundary (part + 1))) steps
  let first := Task.spawn (fun () => chunk 0)
  let second := Task.spawn (fun () => chunk 1)
  let third := Task.spawn (fun () => chunk 2)
  let last := chunk 3
  return first.get ++ second.get ++ third.get ++ last

set_option futureproof.parallel false in
fn sequential(seeds : array[UInt64], steps : nat) returns(array[int]) {
  return seeds.map(lambda seed: endpoint(seed, steps));
}

set_option futureproof.maxWorkers 4 in
fn parallel(seeds : array[UInt64], steps : nat) returns(array[int]) {
  return seeds.map(lambda seed: endpoint(seed, steps));
}

proof_theorem sameEndpoints(seeds : array[UInt64], steps : nat) returns(
    sequential(seeds, steps) equals native(seeds, steps) and
    parallel(seeds, steps) equals native(seeds, steps)) {
  all { reflexive; reflexive; }
}

#check_proof_axioms sameEndpoints
#check_proof_axioms FutureProof.Collections.mapArray_eq_runtime

def measure (mode : String) (run : Array UInt64 → Nat → Array Int)
    (seeds : Array UInt64) (steps : Nat) (expected : Array Int) : IO Unit := do
  let start ← IO.monoNanosNow
  let actual := run seeds steps
  let elapsed := (← IO.monoNanosNow) - start
  unless actual == expected do throw <| IO.userError s!"{mode} endpoints differ"
  IO.println (Lean.Json.mkObj [
    ("mode", Lean.toJson mode), ("nanoseconds", Lean.toJson elapsed),
    ("paths", Lean.toJson seeds.size), ("steps", Lean.toJson steps)]).compress

end Walk

def main (arguments : List String) : IO Unit := do
  let [roundText, pathsText, stepsText] := arguments
    | throw <| IO.userError "expected round, path count and step count"
  let round := roundText.toNat!
  let paths := pathsText.toNat!
  let seeds := (Array.range paths).map fun path => (path + 1 + round * paths).toUInt64
  let steps := stepsText.toNat!
  let expected := Walk.native seeds steps
  let modes := #[("native", Walk.native), ("serial", Walk.sequential),
    ("parallel", Walk.parallel), ("tasks", Walk.nativeTasks)]
  for slot in [:modes.size] do
    let index := (slot + round) % modes.size
    let (mode, run) := modes[index]!
    Walk.measure mode run seeds steps expected
