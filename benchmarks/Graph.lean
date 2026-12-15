import FutureProof

open Lean Elab Term

namespace GraphPerformance

def fixture (size : Nat) : Array FutureProof.Node := Id.run do
  let mut nodes := #[]
  for index in [:size] do
    let localId : FVarId := ⟨Name.num `benchmark index⟩
    let value := if index == 0 then mkNatLit 0 else
      mkApp2 (mkConst ``Nat.add) (mkFVar ⟨Name.num `benchmark (index / 2)⟩) (mkNatLit 1)
    nodes := nodes.push {
      step := { id := mkIdent (Name.num `step index), type? := none, value := ⟨Syntax.missing⟩ }
      binding := mkFVar localId
      type := mkConst ``Nat
      value? := some value
    }
  return nodes

end GraphPerformance

set_option maxHeartbeats 0
set_option maxRecDepth 100000

run_elab do
  for size in #[256, 1024, 4096] do
    let nodes := GraphPerformance.fixture size
    for metadata in #[false, true] do
      let started ← IO.monoMsNow
      let mut observed := 0
      let mut round := 0
      while round < 3 do
        if metadata then
          let entries ← FutureProof.graph nodes
          observed := observed + entries.size
        else
          let entries := FutureProof.dependencies nodes
          observed := observed + entries.size
        round := round + 1
      let elapsed := (← IO.monoMsNow) - started
      logInfo m!"graph nodes={size} metadata={metadata} rounds=3 elapsed_ms={elapsed} observed={observed}"
  for size in #[4096, 65536] do
    let keys := (Array.range size).map fun index => (index * 1103515245 + 12345) % 65521
    for radix in #[false, true] do
      let started ← IO.monoMsNow
      let mut observed := 0
      let mut round := 0
      while round < 3 do
        let order := if radix then FutureProof.radixOrder keys else
          (Array.range size).qsort fun left right =>
            keys[left]! < keys[right]! || (keys[left]! == keys[right]! && left < right)
        observed := observed + order[round]!
        round := round + 1
      let elapsed := (← IO.monoMsNow) - started
      logInfo m!"order keys={size} radix={radix} rounds=3 elapsed_ms={elapsed} observed={observed}"

run_elab do
  for size in #[256, 1024, 4096] do
    let nodes := GraphPerformance.fixture size
    let order := FutureProof.radixOrder ((FutureProof.dependencies nodes).map (·.wave))
    let result := nodes.back!.binding
    let started ← IO.monoNanosNow
    let mut body := result
    let mut assemblyRounds := 5
    while assemblyRounds > 0 do
      body ← FutureProof.buildProofBody nodes order result
      assemblyRounds := assemblyRounds - 1
    let elapsed := (← IO.monoNanosNow) - started
    logInfo m!"assembly nodes={size} rounds=5 elapsed_ns={elapsed} depth={body.approxDepth}"
    let steps := (Array.range size).map fun index => ({
      id := mkIdent (Name.num `binding index)
      type? := none
      value := ⟨Syntax.mkNumLit "0"⟩
    } : FutureProof.Step)
    let started ← IO.monoNanosNow
    let mut observed := 0
    let mut preparationRounds := 3
    while preparationRounds > 0 do
      observed := observed + (← FutureProof.lowerProof steps ⟨Syntax.mkNumLit "0"⟩
        (some (mkConst ``Nat)) fun prepared result => do
          discard <| Meta.inferType result
          return prepared.size)
      preparationRounds := preparationRounds - 1
    let elapsed := (← IO.monoNanosNow) - started
    logInfo m!"preparation bindings={size} rounds=3 elapsed_ns={elapsed} observed={observed}"
