import Repair.DeclarationPlanning

open Lean Elab Term Meta FutureProof

set_option linter.unusedVariables false

namespace UniverseInferenceTests

universe u

struct Carrier {
  values : Type u;
  value : values;
}

fn readCarrier(carrier : Carrier) returns(carrier.values) {
  return carrier.value;
}

fn carrierReader(carrier : Carrier) returns(fn() returns(carrier.values)) {
  return lambda (): carrier.value;
}

fn inferredCarrier() returns(Carrier) {
  return Carrier(values = nat, value = 7);
}

interface Select(valueType : Type u) { select : fn(valueType) returns(valueType); }

struct Library {
  values : Type u;
  selection : Select(values);
}

fn selectWith(library : Library, value : library.values) returns(library.values) {
  return using(library.selection) Select.select(value);
}

set_option futureproof.parallel true in
fn mapCarrier(carrier : Carrier, values : list[carrier.values]) returns(list[carrier.values]) {
  return values.map(lambda value: value);
}

set_option futureproof.parallel false in
fn sequentialMapCarrier(carrier : Carrier, values : list[carrier.values]) returns(list[carrier.values]) {
  return values.map(lambda value: value);
}

run_cmd do
  let parallelBody := (← getConstInfo `UniverseInferenceTests.mapCarrier).value?
  let sequentialBody := (← getConstInfo `UniverseInferenceTests.sequentialMapCarrier).value?
  let wrapper := fun (value : Expr) => (value.find? (fun expression => expression.isConstOf `FutureProof.Collections.mapList)).isSome
  unless parallelBody.any wrapper && !sequentialBody.any wrapper do
    throwError "universe inference changed the configured pure collection execution policy"

#check_proof_axioms mapCarrier
#check_proof_axioms sequentialMapCarrier

def smallValue (carrier : Carrier.{0}) : Nat := 0
theorem smallEvidence (carrier : Carrier.{0}) : True := True.intro

fn specializedCarrier(carrier : Carrier) returns(nat) {
  return smallValue(carrier);
}

fn specializedThroughProofs(carrier : Carrier) returns(nat) {
  solve first : True from smallEvidence(carrier);
  solve second : True from smallEvidence(carrier);
  return 3;
}

fn specializedByRace(carrier : Carrier) returns(nat) {
  solve evidence : True from derive { any { using smallEvidence(carrier); using smallEvidence(carrier); } };
  return 3;
}

fn specializedByRecipe(carrier : Carrier) returns(nat) {
  solve evidence : True from derive { using smallEvidence(carrier) };
  return 3;
}

example : readCarrier(Carrier(values = nat, value = 7)) equals 7 := rfl
example : carrierReader(Carrier(values = nat, value = 7))() equals 7 := rfl
example : inferredCarrier().value equals (7 : nat) := rfl
example : readCarrier(Carrier(values = Type, value = nat)) equals nat := rfl
example : carrierReader(Carrier(values = Type, value = nat))() equals nat := rfl

run_cmd do
  let expected : Array (Name × Nat) := #[
    (`UniverseInferenceTests.readCarrier, 1),
    (`UniverseInferenceTests.carrierReader, 1),
    (`UniverseInferenceTests.selectWith, 1),
    (`UniverseInferenceTests.inferredCarrier, 0),
    (`UniverseInferenceTests.specializedCarrier, 0),
    (`UniverseInferenceTests.specializedThroughProofs, 0),
    (`UniverseInferenceTests.specializedByRace, 0),
    (`UniverseInferenceTests.specializedByRecipe, 0)]
  for (name, levels) in expected do
    let information ← getConstInfo name
    unless information.levelParams.length == levels && !information.type.hasMVar &&
        !(information.value?.any Expr.hasMVar) do
      throwError "generic inference published an unresolved or wrongly specialized declaration: {name}"
  DeclarationPlanningTests.rejectsText "fn missingCarrier(carrier : Carrier) returns(carrier.values) { return hole; }"
    `missingCarrier "dsl.unresolved_hole"
  DeclarationPlanningTests.rejectsText "fn admittedCarrier(carrier : Carrier) returns(carrier.values) { return sorry; }"
    `admittedCarrier "dsl.incomplete_proof"

run_cmd do
  let finished ← DeclarationPlanningTests.inspectText "fn inspectedCarrier(carrier : Carrier) returns(carrier.values) { return carrier.value; }"
  unless finished.complete && finished.declarationChecked do
    throwError "a complete generic function did not pass final declaration checking"
  let draft ← DeclarationPlanningTests.inspectText "fn openCarrier(carrier : Carrier) returns(carrier.values) { return hole; }"
  unless !draft.complete && !draft.declarationChecked && draft.nodes[draft.result]!.status == .open do
    throwError "a generic value hole was accepted as a completed declaration"

proof_fill
fn repairedCarrier(carrier : Carrier) returns(carrier.values) { return hole; }
with { return from carrier.value; }

example : repairedCarrier(Carrier(values = Type, value = nat)) equals nat := rfl

run_cmd do
  let nested ← DeclarationPlanningTests.inspectText
    "fn nestedCarrier(carrier : Carrier) returns(fn(carrier.values) returns(carrier.values)) { return lambda (value : carrier.values): hole; }"
  let openNodes := nested.nodes.filter (fun node => node.status == .open)
  unless !nested.complete && !nested.declarationChecked && openNodes.size == 1 &&
      openNodes[0]!.path == #[0, 0, 0] && openNodes[0]!.context.any (fun fact =>
        fact.name == "value" && fact.type == openNodes[0]!.goal) do
    throwError "a generic lambda hole lost its dependent input type"
  let scopedDraft ← DeclarationPlanningTests.inspectText
    "fn scopedCarrier(library : Library, value : library.values) returns(library.values) { return using(library.selection) hole; }"
  let openNodes := scopedDraft.nodes.filter (fun node => node.status == .open)
  unless !scopedDraft.complete && !scopedDraft.declarationChecked && openNodes.size == 1 &&
      openNodes[0]!.path == #[0, 0, 0] && openNodes[0]!.context.any (fun fact => fact.name == "value") &&
      !scopedDraft.nodes.any (fun node => node.context.any (fun fact => fact.name == "selectedInterface")) do
    throwError "a scoped generic repair exposed an implementation binding or lost its input"
  let namedScope ← DeclarationPlanningTests.inspectText
    "fn namedScope(selectedInterface : nat, library : Library, value : library.values) returns(library.values) { return using(library.selection) hole; }"
  let some openNode := namedScope.nodes.find? (fun node => node.status == .open)
    | throwError "missing scoped value hole"
  unless openNode.context.countP (fun fact => fact.name == "selectedInterface" && fact.type == "nat") == 1 do
    throwError "a real author binding was hidden with the compiler dictionary"

proof_fill
fn repairedNestedCarrier(carrier : Carrier) returns(fn(carrier.values) returns(carrier.values)) {
  return lambda (value : carrier.values): hole;
} with { at [0, 0, 0] from value; }

proof_fill
fn repairedSelectionUse(library : Library, value : library.values) returns(library.values) {
  return using(library.selection) hole;
} with { at [0, 0, 0] from Select.select(value); }

section
local impl genericSelection(library : Library) returns(Select(library.values)) {
  return library.selection;
}
proof_fill
local impl repairedSelection(library : Library) returns(Select(library.values)) {
  return hole;
} with { return from library.selection; }
run_cmd do
  DeclarationPlanningTests.rejectsText
    "local impl missingSelection(library : Library) returns(Select(library.values)) { return hole; }"
    `missingSelection "dsl.unresolved_hole"
end

example (library : Library.{1}) : genericSelection(library) equals library.selection := rfl
example (library : Library.{1}) : repairedSelection(library) equals library.selection := rfl

example : repairedNestedCarrier(Carrier(values = Type, value = nat))(str) equals str := rfl
example : repairedSelectionUse(Library(values = Type, selection = Select(Type)(select = lambda value: value)), nat) equals nat := rfl

#check_proof_axioms repairedNestedCarrier
#check_proof_axioms repairedSelectionUse
#check_proof_axioms genericSelection
#check_proof_axioms repairedSelection

fn repeatCarrier(carrier : Carrier, remaining : nat) returns(carrier.values) decreases(remaining) {
  return if (remaining equals 0) { return carrier.value; }
    else { return repeatCarrier(carrier, remaining - 1); };
}

proof_fill
fn repairedRepeat(carrier : Carrier, remaining : nat) returns(carrier.values) decreases(remaining) {
  return if (remaining equals 0) { return hole; }
    else { return repairedRepeat(carrier, remaining - 1); };
} with { at [0, 0, 0] from carrier.value; }

proof_fill
mutual {
  fn peerCarrier(carrier : Carrier) returns(carrier.values) { return peerValue(carrier); }
  fn peerValue(carrier : Carrier) returns(carrier.values) { return hole; }
} with { at [1, 0] from carrier.value; }

proof_theorem repairedRepeatWorks() returns(
    repairedRepeat(Carrier(values = Type, value = nat), 2) equals nat) {
  return derive { simplify [repairedRepeat] };
}
#check_proof_axioms repairedRepeatWorks
example : peerCarrier(Carrier(values = Type, value = nat)) equals nat := rfl

#check_proof_axioms repeatCarrier
#check_proof_axioms repairedRepeat
#check_proof_axioms peerCarrier
#check_proof_axioms peerValue
#check_proof_axioms repairedCarrier
#check_proof_axioms readCarrier
#check_proof_axioms carrierReader
#check_proof_axioms inferredCarrier
#check_proof_axioms selectWith
#check_proof_axioms specializedCarrier
#check_proof_axioms specializedThroughProofs
#check_proof_axioms specializedByRace
#check_proof_axioms specializedByRecipe

end UniverseInferenceTests
