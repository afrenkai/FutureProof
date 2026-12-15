import Backend.MutualFunctions
open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace DeclarationHeaderTests

def inspectText (text : String) : Command.CommandElabM Draft := do
  let .ok command := Parser.runParserCategory (← getEnv) `command text
    | throwError "declaration header fixture did not parse"
  let source ← liftMacroM (parseDeclarationSource command)
  let draft ← inspectDeclarationSource source
  for member in source.members do
    if (← getEnv).contains (declarationFullName (← getCurrNamespace) member.name.getId) then
      throwError "draft inspection exported its declaration"
  return draft

abbrev LocalFamily.Value := Nat

run_cmd do
  let finished ← inspectText
    "fn Qualified.count(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return 0; } else { return count(value - 1) + 1; }; }"
  unless finished.complete && finished.declarationChecked do
    throwError "a qualified function could not use its short recursive name"
  let alias ← inspectText "fn LocalFamily.read(value : Value) returns(Value) { return value; }"
  unless alias.complete && alias.declarationChecked do
    throwError "a qualified signature could not see its declaration namespace"
  let group ← inspectText
    "mutual { fn Common.even(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return true; } else { return odd(value - 1); }; } fn Common.odd(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return false; } else { return even(value - 1); }; } }"
  unless group.complete && group.declarationChecked do
    throwError "a qualified mutual group lost its common namespace"
  let separate ← inspectText
    "mutual { fn Left.even(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return true; } else { return Right.odd(value - 1); }; } fn Right.odd(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return false; } else { return Left.even(value - 1); }; } }"
  unless separate.complete && separate.declarationChecked do
    throwError "a mutual group changed its distinct declaration namespaces"

run_cmd do
  let draft ← inspectText
    "fn missingMeasure(value : nat) returns(nat) decreases((hole : nat)) { return if (value equals 0) { return 0; } else { return missingMeasure(value - 1) + 1; }; }"
  let pending := draft.nodes.filter (fun node => node.status == .open)
  unless !draft.complete && pending.size == 1 && pending[0]!.name == "measure" &&
      pending[0]!.path == #[2] && pending[0]!.goal == "nat" &&
      pending[0]!.context.any (fun fact => fact.name == "value" && fact.type == "nat") &&
      draft.nodes[draft.result]!.waitingOn == #[pending[0]!.index] do
    throwError "a typed recursion measure hole lost its repair path, type, or context"
  let wrong ← inspectText
    "fn wrongMeasureValue(value : nat) returns(nat) decreases((\"bad\" : nat)) { return if (value equals 0) { return 0; } else { return wrongMeasureValue(value - 1) + 1; }; }"
  unless wrong.nodes.any (fun node => node.path == #[2] && node.name == "measure" && node.goal == "nat" &&
      node.status == .failed && node.context.any (fun fact => fact.name == "value" && fact.type == "nat")) do
    throwError "a wrongly typed measure lost its expected type or parameters"
  let bothHeaders ← inspectText
    "fn missingHeaders(value : nat) returns(nat) decreases((hole : nat)) using(hole) { return if (value equals 0) { return 0; } else { return missingHeaders(value - 1) + 1; }; }"
  let measure := bothHeaders.nodes.filter (fun node => node.status == .open)
  unless measure.size == 1 && measure[0]!.name == "measure" && measure[0]!.goal == "nat" &&
      measure[0]!.path == #[2] do
    throwError "an unfinished measure was confused with its dependent decrease proof"
  let group ← inspectText
    "mutual { fn measureA(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return 0; } else { return measureB(value - 1) + 1; }; } fn measureB(value : nat) returns(nat) decreases((hole : nat)) { return if (value equals 0) { return 0; } else { return measureA(value - 1) + 1; }; } }"
  let holes := group.nodes.filter (fun node => node.status == .open)
  unless holes.size == 1 && holes[0]!.name == "measureB.measure" && holes[0]!.path == #[1, 2] &&
      holes[0]!.goal == "nat" do
    throwError "a mutual measure hole was attributed to the wrong member"

proof_fill
fn fixedMeasure(value : nat) returns(nat) decreases((hole : nat)) {
  return if (value equals 0) { return 0; } else { return fixedMeasure(value - 1) + 1; };
} with { at [2] from value; }
#check_proof_axioms fixedMeasure

proof_fill
fn fixedWrongMeasure(value : nat) returns(nat) decreases(("bad" : nat)) {
  return if (value equals 0) { return 0; } else { return fixedWrongMeasure(value - 1) + 1; };
} with { at [2] from value; }
#check_proof_axioms fixedWrongMeasure

proof_fill
fn Qualified.fixedBody(value : nat) returns(nat) decreases(value) {
  return if (value equals 0) { return hole; } else { return fixedBody(value - 1) + 1; };
} with { at [0, 0, 0] from 0; }
#check_proof_axioms Qualified.fixedBody

proof_fill
mutual {
  fn Common.even(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return odd(value - 1); };
  }
  fn Common.odd(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return even(value - 1); };
  }
} with { at [0, 0, 0, 0] from true; at [1, 0, 0, 0] from false; }
#check_proof_axioms Common.even
#check_proof_axioms Common.odd

fn _root_.DeclarationHeaderAbsolute.valueType() returns(Type) { return nat; }
fn absoluteTyped(value : DeclarationHeaderAbsolute.valueType()) returns(nat) { return value; }
#check_proof_axioms _root_.DeclarationHeaderAbsolute.valueType
#check_proof_axioms absoluteTyped

proof_fill
fn _root_.DeclarationHeaderAbsolute.count(value : nat) returns(nat) decreases(value) {
  return if (value equals 0) { return hole; } else { return count(value - 1) + 1; };
} with { at [0, 0, 0] from 0; }
#check_proof_axioms _root_.DeclarationHeaderAbsolute.count

proof_theorem headerRepairsWork() returns(
    fixedMeasure(4) equals 4 and fixedWrongMeasure(4) equals 4 and Qualified.fixedBody(4) equals 4 and Common.even(4) equals true and
    Common.odd(4) equals false and DeclarationHeaderAbsolute.count(4) equals 4 and absoluteTyped(3) equals 3) {
  return derive { simplify goal [fixedMeasure, fixedWrongMeasure, Qualified.fixedBody, Common.even, Common.odd, DeclarationHeaderAbsolute.count, absoluteTyped] };
}
#check_proof_axioms headerRepairsWork

run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_fill fn wrongMeasure(value : nat) returns(nat) decreases((hole : nat)) { return if (value equals 0) { return 0; } else { return wrongMeasure(value - 1); }; } with { at [2] from true; }"
    `wrongMeasure "dsl.type_mismatch"

end DeclarationHeaderTests
