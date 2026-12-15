import Repair.DeclarationHeaders
open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace HeaderInspectionTests

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn allParts(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) { return if (value equals 0) { return hole; } else { return allParts(value - 1) + 1; }; }"
  let pending := draft.nodes.filter (fun node => node.status == .open)
  unless pending.size == 3 && pending.map (·.path) == #[#[0, 0, 0], #[2, 0, 0], #[2, 1, 0]] &&
      pending.all (fun node => node.goal == "nat" && node.parents.isEmpty && node.waitingOn.isEmpty &&
        node.context.any (fun fact => fact.name == "value" && fact.type == "nat")) &&
      draft.nodes[draft.result]!.waitingOn == pending.map (·.index) &&
      draft.nodes[draft.result]!.repairKind.isEmpty do
    throwError "independent body and measure holes lost their types, paths, or independence"
  let wrong ← DeclarationHeaderTests.inspectText
    "fn unknownMetric(value : nat) returns(nat) decreases((missingValue : nat)) { return if (value equals 0) { return 0; } else { return unknownMetric(value - 1) + 1; }; }"
  unless wrong.nodes.any (fun node => node.path == #[2] && node.status == .failed && node.goal == "nat" &&
      node.context.any (fun fact => fact.name == "value" && fact.type == "nat") &&
      node.diagnostic.any (fun diagnostic => (diagnostic.getObjValAs? String "code").toOption == some "dsl.unknown_name")) do
    throwError "a typed unknown measure lost its failed repair task"

run_cmd do
  let group ← DeclarationHeaderTests.inspectText
    "mutual { fn even(value : nat) returns(bool) decreases((hole : nat)) { return if (value equals 0) { return hole; } else { return odd(value - 1); }; } fn odd(value : nat) returns(bool) decreases((hole : nat)) { return if (value equals 0) { return hole; } else { return even(value - 1); }; } }"
  let pending := group.nodes.filter (fun node => node.status == .open)
  unless pending.size == 4 && pending.map (·.path) == #[#[0, 0, 0, 0], #[0, 2], #[1, 0, 0, 0], #[1, 2]] &&
      pending.all (fun node => node.parents.isEmpty && node.waitingOn.isEmpty) do
    throwError "a mutual group did not expose every independent body and measure task"

run_cmd do
  let factory ← DeclarationHeaderTests.inspectText
    "fn nestedFactory() returns(fn() returns(fn(value : nat) returns(nat))) decreases((hole : nat)) { return lambda: lambda (value : nat): if (value equals 0) { return 0; } else { return nestedFactory()()(value - 1) + 1; }; }"
  let some measure := factory.nodes.find? (fun node => node.path == #[2])
    | throwError "a returned function lost its measure task"
  unless measure.goal == "nat" && measure.context.any (fun fact => fact.name == "value" && fact.type == "nat") &&
      measure.context.all (fun fact => fact.type != "Unit") do
    throwError "hidden call tokens leaked into a returned function's measure context"
  let explicit ← DeclarationHeaderTests.inspectText
    "fn explicitUnit(token : tuple(), value : nat) returns(nat) decreases((hole : nat)) { return if (value equals 0) { return 0; } else { return explicitUnit(token, value - 1) + 1; }; }"
  unless explicit.nodes.any (fun node => node.path == #[2] && node.context.any (fun fact => fact.name == "token" && fact.type == "Unit")) do
    throwError "an explicit unit parameter was hidden from a measure context"
  let shadowed ← DeclarationHeaderTests.inspectText
    "fn shadowed(label : str) returns(fn(label : nat) returns(nat)) decreases((hole : nat)) { return lambda (label : nat): if (label equals 0) { return 0; } else { return shadowed(\"again\")(label - 1) + 1; }; }"
  unless shadowed.nodes.any (fun node => node.path == #[2] &&
      node.context.any (fun fact => fact.name == "label" && fact.type == "nat") &&
      node.context.any (fun fact => fact.name == "input0" && fact.type == "str")) do
    throwError "a measure context disagreed with the compiler's shadowed parameter names"

proof_fill
fn allParts(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) {
  return if (value equals 0) { return hole; } else { return allParts(value - 1) + 1; };
} with { at [0, 0, 0] from 0; at [2, 0, 0] from value; at [2, 1, 0] from 0; }
#check_proof_axioms allParts

proof_fill
fn wholeMeasure(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) {
  return if (value equals 0) { return 0; } else { return wholeMeasure(value - 1) + 1; };
} with { at [2] from tuple(value, 0); }
#check_proof_axioms wholeMeasure

proof_fill
fn repairedUnknown(value : nat) returns(nat) decreases((missingMetric : nat)) {
  return if (value equals 0) { return 0; } else { return repairedUnknown(value - 1) + 1; };
} with { at [2] from value; }
#check_proof_axioms repairedUnknown

proof_fill
fn nestedFactory() returns(fn() returns(fn(value : nat) returns(nat))) decreases((hole : nat)) {
  return lambda: lambda (value : nat):
    if (value equals 0) { return 0; } else { return nestedFactory()()(value - 1) + 1; };
} with { at [2] from value; }
#check_proof_axioms nestedFactory

proof_fill
mutual {
  fn even(value : nat) returns(bool) decreases((hole : nat)) {
    return if (value equals 0) { return hole; } else { return odd(value - 1); };
  }
  fn odd(value : nat) returns(bool) decreases((hole : nat)) {
    return if (value equals 0) { return hole; } else { return even(value - 1); };
  }
} with { at [0, 0, 0, 0] from true; at [0, 2] from value; at [1, 0, 0, 0] from false; at [1, 2] from value; }
#check_proof_axioms even
#check_proof_axioms odd

proof_theorem repairsWork() returns(allParts(4) equals 4 and wholeMeasure(4) equals 4 and repairedUnknown(4) equals 4 and
    nestedFactory()()(4) equals 4 and even(4) equals true and odd(4) equals false) {
  return derive { simplify goal [allParts, wholeMeasure, repairedUnknown, nestedFactory, even, odd] };
}
#check_proof_axioms repairsWork

proof_theorem allPartsIdentity() returns(forall (value : nat), allParts(value) equals value) {
  return derive { induction { simplify goal [allParts] } };
}
#check_proof_axioms allPartsIdentity

proof_fill
fn listLength(values : list[nat]) returns(nat) decreases structurally((hole : list[nat])) {
  return match (values) {
    case [] { return 0; }
    case [head, *tail] { return listLength(tail) + 1; }
  };
} with { at [2] from values; }
#check_proof_axioms listLength

proof_theorem listLengthCorrect() returns(forall (values : list[nat]), listLength(values) equals values.length) {
  return derive { induction { simplify goal [listLength] } };
}
#check_proof_axioms listLengthCorrect

run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_fill fn partialMeasure(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) { return if (value equals 0) { return 0; } else { return partialMeasure(value - 1); }; } with { at [2, 0, 0] from value; }"
    `partialMeasure "dsl.unresolved_hole"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn wrongTuple(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) { return if (value equals 0) { return 0; } else { return wrongTuple(value - 1); }; } with { at [2] from value; }"
    `wrongTuple "dsl.type_mismatch"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn noDeclarationReplacement(value : nat) returns(nat) decreases((hole : nat)) { return if (value equals 0) { return 0; } else { return noDeclarationReplacement(value - 1); }; } with { at [] from 0; }"
    `noDeclarationReplacement "dsl.invalid_replacement"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn overlappingMeasures(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) { return if (value equals 0) { return 0; } else { return overlappingMeasures(value - 1); }; } with { at [2] from tuple(value, 0); at [2, 0, 0] from value; }"
    `overlappingMeasures "dsl.invalid_replacement"

end HeaderInspectionTests
