import FutureProof

open Lean FutureProof

#guard prefixOffsets #[] == #[0]
#guard prefixOffsets #[3, 0, 2] == #[0, 3, 3, 5]
#check_proof_axioms FutureProof.prefixOffsets_eq
#guard packReady #[] 4 == #[]
#guard packReady #[false, false, false] 4 == #[]
#guard packReady #[false, true, false, true, true] 3 == #[1, 3, 4]
#guard radixOrder #[] == #[]
#guard radixOrder #[7] == #[0]
#guard radixOrder #[2, 0, 2, 1] == #[1, 3, 0, 2]
#guard radixOrder #[0, 0, 1, 1] == #[0, 1, 2, 3]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#guard Id.run do
  for size in #[63, 64, 65, 257, 1024] do
    let keys := (Array.range size).map fun index => (index * 1103515245 + 12345) % 4093
    let expected := (Array.range size).qsort fun left right =>
      keys[left]! < keys[right]! || (keys[left]! == keys[right]! && left < right)
    unless radixOrder keys == expected do return false
    for workers in #[2, 3, 8] do
      unless radixOrder keys 0 workers workers == expected &&
        radixOrder keys 0 workers 1 == expected do return false
  return true

#guard Id.run do
  let keys := (Array.range 129).map fun index => ((128 - index) % 7) * 2 ^ 130 + index % 3
  let expected := (Array.range keys.size).qsort fun left right =>
    keys[left]! < keys[right]! || (keys[left]! == keys[right]! && left < right)
  return radixOrder keys == expected && radixOrder keys 0 4 4 == expected

namespace GraphAlgorithms

def binding (index : Nat) : Expr := mkFVar ⟨Name.num `binding index⟩

def fixture (size : Nat) : Array Node := Id.run do
  let mut nodes := #[]
  for index in [:size] do
    let value := if index == 0 then mkNatLit 0 else
      mkApp2 (mkConst ``Nat.add) (binding (index / 2))
        (mkApp2 (mkConst ``Nat.add) (binding (index / 3)) (binding (index / 2)))
    let type := if index == 0 || index % 4 != 0 then mkConst ``Nat else
      mkApp2 (mkConst ``Vector [Level.zero]) (mkConst ``Nat) (binding (index - 1))
    nodes := nodes.push {
      step := { id := mkIdent (Name.num `step index), type? := none, value := ⟨Syntax.missing⟩ }
      binding := binding index
      type, value? := some value
    }
  return nodes

def reference (nodes : Array Node) : Array Dependency := Id.run do
  let mut resolved : Array Dependency := #[]
  for index in [:nodes.size] do
    let node := nodes[index]!
    let value := node.value?.getD node.binding
    let parents := resolved.filterMap fun parent =>
      let priorBinding := nodes[parent.index]!.binding
      if (node.type.find? (· == priorBinding)).isSome || (value.find? (· == priorBinding)).isSome then
        some parent.index
      else none
    let wave := parents.foldl (fun depth parent => max depth (resolved[parent]!.wave + 1)) 0
    resolved := resolved.push { index, parents, wave }
  return resolved

end GraphAlgorithms

#guard Id.run do
  let nodes := GraphAlgorithms.fixture 128
  let actual := dependencies nodes
  let expected := GraphAlgorithms.reference nodes
  return actual.map (fun entry => (entry.index, entry.parents, entry.wave)) ==
    expected.map (fun entry => (entry.index, entry.parents, entry.wave))

#guard Id.run do
  let nodes := GraphAlgorithms.fixture 2
  let external := mkFVar ⟨`externalBinding⟩
  let nodes := nodes.modify 1 fun node => { node with
    value? := some (mkApp2 (mkConst ``Nat.add) external node.binding) }
  return (dependencies nodes).map (·.parents) == #[#[], #[]]

#guard Id.run do
  let nodes := GraphAlgorithms.fixture 129
  let value := (Array.range 128).foldl (fun total index =>
    mkApp2 (mkConst ``Nat.add) total (GraphAlgorithms.binding index)) (mkNatLit 0)
  let nodes := nodes.modify 128 fun node => { node with value? := some value }
  return (dependencies nodes)[128]!.parents == Array.range 128

namespace GraphAlgorithms

set_option linter.unusedVariables false in
def wideAssembly : Nat := proof {
  const node0 = 0;
  const node1 = 0;
  const node2 = node0 + 1;
  const node3 = 0;
  const node4 = node2 + 1;
  const node5 = 0;
  const node6 = node4 + 1;
  const node7 = 0;
  const node8 = node6 + 1;
  const node9 = 0;
  const node10 = node8 + 1;
  const node11 = 0;
  const node12 = node10 + 1;
  const node13 = 0;
  const node14 = node12 + 1;
  const node15 = 0;
  const node16 = node14 + 1;
  const node17 = 0;
  const node18 = node16 + 1;
  const node19 = 0;
  const node20 = node18 + 1;
  const node21 = 0;
  const node22 = node20 + 1;
  const node23 = 0;
  const node24 = node22 + 1;
  const node25 = 0;
  const node26 = node24 + 1;
  const node27 = 0;
  const node28 = node26 + 1;
  const node29 = 0;
  const node30 = node28 + 1;
  const node31 = 0;
  const node32 = node30 + 1;
  const node33 = 0;
  const node34 = node32 + 1;
  const node35 = 0;
  const node36 = node34 + 1;
  const node37 = 0;
  const node38 = node36 + 1;
  const node39 = 0;
  const node40 = node38 + 1;
  const node41 = 0;
  const node42 = node40 + 1;
  const node43 = 0;
  const node44 = node42 + 1;
  const node45 = 0;
  const node46 = node44 + 1;
  const node47 = 0;
  const node48 = node46 + 1;
  const node49 = 0;
  const node50 = node48 + 1;
  const node51 = 0;
  const node52 = node50 + 1;
  const node53 = 0;
  const node54 = node52 + 1;
  const node55 = 0;
  const node56 = node54 + 1;
  const node57 = 0;
  const node58 = node56 + 1;
  const node59 = 0;
  const node60 = node58 + 1;
  const node61 = 0;
  const node62 = node60 + 1;
  const node63 = 0;
  const node64 = node62 + 1;
  const node65 = 0;
  const node66 = node64 + 1;
  const node67 = 0;
  const node68 = node66 + 1;
  const node69 = 0;
  const node70 = node68 + 1;
  return node70;
}

end GraphAlgorithms

example : GraphAlgorithms.wideAssembly = 35 := rfl

run_cmd Lean.Elab.Command.liftTermElabM do
  let sizeBinding := mkFVar ⟨`size⟩
  let paddingBinding := mkFVar ⟨`padding⟩
  let indexBinding := mkFVar ⟨`index⟩
  let nodes : Array Node := #[
    { step := {id := mkIdent `size, type? := none, value := ⟨Syntax.missing⟩}
      binding := sizeBinding, type := mkConst ``Nat, value? := some (mkNatLit 2) },
    { step := {id := mkIdent `padding, type? := none, value := ⟨Syntax.missing⟩}
      binding := paddingBinding, type := mkConst ``Nat, value? := some (mkNatLit 7) },
    { step := {id := mkIdent `index, type? := none, value := ⟨Syntax.missing⟩}
      binding := indexBinding, type := mkApp (mkConst ``Fin) sizeBinding, value? := none }]
  let body ← buildProofBody nodes #[1, 0, 2] indexBinding (abstractMissing := true)
  let expected ← `(fun value : Fin 2 => value)
  unless !body.hasFVar && (← Lean.Meta.isDefEq body (← Lean.Elab.Term.elabTerm expected none)) do
    throwError "reordered dependent draft binders escaped proof assembly"

run_cmd Lean.Elab.Command.liftTermElabM do
  let fixture := GraphAlgorithms.fixture 4
  let makeJob := fun (index : Nat) (goal : Expr) => { fixture[index]! with
    type := goal
    value? := none
    job? := some (throwError "queue construction executed a job") }
  let easy := mkConst ``True
  let deep := mkApp2 (mkConst ``And) easy easy
  let nodes := #[makeJob 0 deep, fixture[1]!, makeJob 2 easy,
    makeJob 3 (mkApp2 (mkConst ``And) deep (GraphAlgorithms.binding 0))]
  for mode in #["radix", "longFirst", "serialScan", "comparison", "fifo"] do
    let expected := if mode == "fifo" || mode == "longFirst" then #[0, 2, 3] else #[2, 0, 3]
    withOptions (fun opts => futureproof.repairOrder.set (opts.setBool `FutureProof.filling true) mode) do
      unless (← repairQueue nodes) == expected do throwError "unexpected {mode} repair order"
      withOptions (fun opts => futureproof.parallel.set opts false) do
        unless (← repairQueue nodes) == #[0, 2, 3] do throwError "serial jobs were reordered"
