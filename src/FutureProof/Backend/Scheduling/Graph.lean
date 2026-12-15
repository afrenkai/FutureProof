module

public import FutureProof.Backend.Proof.Model
public import Lean.Util.CollectFVars

@[expose] public section

open Lean

namespace FutureProof

def prefixOffsets (counts : Array Nat) (workers : Nat := 1) : Array Nat :=
  Collections.scanArrayRuntime { workers, minChunkSize := 1 } counts reducers.nat_sum

theorem prefixOffsets_eq (counts : Array Nat) (workers : Nat) :
    prefixOffsets counts workers = (counts.toList.scanl Nat.add 0).toArray := by
  unfold prefixOffsets
  rw [Collections.scanArrayRuntime_eq]
  rfl

def packReady (ready : Array Bool) (workers : Nat) : Array Nat := Id.run do
  let offsets := prefixOffsets (ready.map Bool.toNat) workers
  let mut packed := Array.replicate offsets.back! 0
  for index in [:ready.size] do
    if ready[index]! then packed := packed.set! offsets[index]! index
  return packed

def scatterDigit (keys order : Array Nat) (shift chunks scanWorkers : Nat) : Array Nat := Id.run do
  let digit := fun position => (keys[order[position]!]! >>> shift) &&& 255
  let start := fun chunk => order.size * chunk / chunks
  let histogram := fun chunk => Id.run do
    let mut counts := Array.replicate 256 0
    for position in [start chunk : start (chunk + 1)] do
      counts := counts.modify (digit position) (· + 1)
    return counts
  let tables := Collections.mapArrayRuntime { workers := chunks, minChunkSize := 1 }
    histogram (Array.range chunks)
  -- Bucket-major offsets put earlier chunks first within each equal digit.
  let counts := (Array.range (256 * chunks)).map fun slot => tables[slot % chunks]![slot / chunks]!
  let mut cursors := prefixOffsets counts scanWorkers
  let mut output := Array.replicate order.size 0
  for chunk in [:chunks] do
    for position in [start chunk : start (chunk + 1)] do
      let slot := digit position * chunks + chunk
      output := output.set! cursors[slot]! order[position]!
      cursors := cursors.modify slot (· + 1)
  return output

def comparisonOrder (keys : Array Nat) : Array Nat :=
  (Array.range keys.size).qsort fun left right =>
    keys[left]! < keys[right]! || (keys[left]! == keys[right]! && left < right)

def radixOrder (keys : Array Nat) (smallCutoff : Nat := 64) (workers scanWorkers : Nat := 1) :
    Array Nat := Id.run do
  let mut order := Array.range keys.size
  if keys.size < 2 then return order
  let mut ordered := true
  for index in [1:keys.size] do
    if keys[index - 1]! > keys[index]! then
      ordered := false
      break
  if ordered then return order
  if keys.size < smallCutoff then return comparisonOrder keys
  let mut remaining := keys.foldl max 0
  let mut shift := 0
  while remaining > 0 do
    order := scatterDigit keys order shift (max 1 (min workers keys.size)) scanWorkers
    shift := shift + 8
    remaining := remaining >>> 8
  return order

def dependencies (nodes : Array Node) : Array Dependency := Id.run do
  let mut resolved : Array Dependency := #[]
  let mut bindings : Std.HashMap FVarId Nat := {}
  for index in [:nodes.size] do
    let node := nodes[index]!
    let value := node.value?.getD node.binding
    let references := collectFVars (collectFVars {} node.type) value
    let parents := references.fvarSet.toArray.filterMap fun localId => bindings.get? localId
    let parents := (radixOrder parents).map fun position => parents[position]!
    let wave := parents.foldl (fun depth parent => max depth (resolved[parent]!.wave + 1)) 0
    resolved := resolved.push { index, parents, wave }
    bindings := bindings.insert node.binding.fvarId! index
  return resolved

end FutureProof
