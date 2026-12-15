import Repair.EvidencePlanning

open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace AutomaticEvidenceTests

fn predecessor(value : nat) returns(nat) { return value - 1; }

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn missingProof(value : nat) returns(nat) decreases(value) { return if (value > 0) { return missingProof(predecessor(value)) + 1; } else { return hole; }; }"
  let some evidence := draft.nodes.find? (fun node => node.path == #[1])
    | throwError "an absent using clause has no typed proof target"
  unless evidence.status == .open && evidence.checks.size == 1 && evidence.goal.contains "predecessor(value)" &&
      evidence.diagnostic.any (fun diagnostic => (diagnostic.getObjValAs? String "code").toOption == some "dsl.missing_recursion_proof") &&
      (draft.nodes.filter (fun node => node.status == .open)).size == 2 &&
      draft.render.contains "supplies using(...)" do
    throwError "a missing recursion proof lost its independent typed insertion target: {(toJson draft).compress}"
  let full ← DeclarationHeaderTests.inspectText
    "fn fullBody(value : nat) returns(nat) decreases(value) { return if (value > 0) { return fullBody(predecessor(value)) + 1; } else { return 0; }; }"
  unless full.nodes[full.result]!.status == .waiting &&
      full.nodes.any (fun node => node.path == #[1] && node.status == .open) do
    throwError "an automatic proof failure was incorrectly attached to the function body: {(toJson full).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn mixed(value : nat) returns(nat) decreases(value) { return if (value > 0) { return mixed(value - 1) + mixed(predecessor(value)); } else { return hole; }; }"
  let some evidence := draft.nodes.find? (fun node => node.path == #[1])
    | throwError "a mixed automatic proof has no insertion target"
  unless evidence.checks.size == 2 && evidence.checks.any (fun check => check.status == .checked) &&
      evidence.checks.any (fun check => check.status == .open) do
    throwError "a new shared proof would bypass a previously solved call: {(toJson draft).compress}"
  let automatic ← DeclarationHeaderTests.inspectText
    "fn automatic(value : nat) returns(nat) decreases(value) { return if (value > 0) { return automatic(value - 1); } else { return hole; }; }"
  unless (automatic.nodes.filter (fun node => node.status == .open)).size == 1 &&
      automatic.nodes.any (fun node => node.path == #[1] && node.status == .checked) do
    throwError "successful automatic reasoning was turned into an unnecessary proof repair"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn unknownMeasure(value : nat) returns(nat) decreases((hole : nat)) { return if (value > 0) { return unknownMeasure(predecessor(value)) + 1; } else { return hole; }; }"
  let some measure := draft.nodes.find? (fun node => node.path == #[2])
    | throwError "an unfinished measure disappeared"
  unless draft.nodes.any (fun node => node.path == #[1] && node.status == .waiting &&
      node.waitingOn.contains measure.index && !node.checks.isEmpty) do
    throwError "a missing proof insertion lost its unfinished measure dependency: {(toJson draft).compress}"

run_cmd do
  let .ok command := Parser.runParserCategory (← getEnv) `command
      "fn unproved(value : nat) returns(nat) decreases(value) { return if (value > 0) { return unproved(predecessor(value)); } else { return 0; }; }"
    | throwError "automatic failure source did not parse"
  let initial ← get
  let message ← try
    Command.withScope (fun scope => {scope with opts := futureproof.diagnosticsJson.set scope.opts false}) <|
      withCommandDiagnostic "automatic proof message" command <| Command.elabCommand command
    pure none
  catch error =>
    if error matches .internal .. then throw error
    pure (some (← error.toMessageData.toString))
  finally
    set initial
  let some message := message | throwError "an unproved automatic decrease was accepted"
  unless message.startsWith "[dsl.proof_failed] automatic decrease:" &&
      message.contains "Automatic reasoning could not verify" && message.contains "using(...)" do
    throwError "the plain-text automatic proof error lost its specific explanation: {message}"

proof_fill
fn count(value : nat) returns(nat) decreases(value) {
  return if (value > 0) { return count(predecessor(value)) + 1; } else { return hole; };
} with { at [0, 1, 0] from 0; at [1] from derive { simplify goal [predecessor, Nat.sub_lt] }; }
#check_proof_axioms count

proof_theorem countIdentity() returns(forall (value : nat), count(value) equals value) {
  return derive { induction { simplify goal [count, predecessor] } };
}
#check_proof_axioms countIdentity

proof_fill
fn mixed(value : nat) returns(nat) decreases(value) {
  return if (value > 0) { return mixed(value - 1) + mixed(predecessor(value)) + 1; } else { return hole; };
} with { at [0, 1, 0] from 0; at [1] from derive { simplify goal [predecessor, Nat.sub_lt] }; }
#check_proof_axioms mixed

proof_theorem mixedComputes() returns(mixed(3) equals 7) {
  return derive { simplify goal [mixed, predecessor] };
}
#check_proof_axioms mixedComputes

proof_fill
fn allParts(value : nat) returns(nat) decreases((hole : nat)) {
  return if (value > 0) { return allParts(predecessor(value)) + 1; } else { return hole; };
} with {
  at [0, 1, 0] from 0;
  at [2] from value;
  at [1] from derive { simplify goal [predecessor, Nat.sub_lt] };
}
#check_proof_axioms allParts

proof_fill
mutual {
  fn left(value : nat) returns(nat) decreases(value) {
    return if (value > 0) { return right(predecessor(value)) + 1; } else { return hole; };
  }
  fn right(value : nat) returns(nat) decreases(value) {
    return if (value > 0) { return left(predecessor(value)) + 1; } else { return hole; };
  }
} with {
  at [0, 0, 1, 0] from 0;
  at [0, 1] from derive { simplify goal [predecessor, Nat.sub_lt] };
  at [1, 0, 1, 0] from 0;
  at [1, 1] from derive { simplify goal [predecessor, Nat.sub_lt] };
}
#check_proof_axioms left
#check_proof_axioms right

namespace Named
fn step(value : nat) returns(nat) { return value - 1; }
end Named

proof_fill
fn Named.count(value : nat) returns(nat) decreases(value) {
  return if (value > 0) { return count(step(value)) + 1; } else { return hole; };
} with { at [0, 1, 0] from 0; at [1] from derive { simplify goal [step, Nat.sub_lt] }; }
#check_proof_axioms Named.count

proof_fill
fn returned() returns(fn(value : nat) returns(nat)) decreases(value) {
  return lambda (value : nat): if (value > 0) { return returned()(predecessor(value)) + 1; } else { return hole; };
} with {
  return from lambda (value : nat): if (value > 0) { return returned()(predecessor(value)) + 1; } else { return 0; };
  at [1] from derive { simplify goal [predecessor, Nat.sub_lt] };
}
#check_proof_axioms returned

run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_fill fn firstOnly(value : nat) returns(nat) decreases(value) { return if (value > 0) { return firstOnly(value - 1) + firstOnly(predecessor(value)); } else { return 0; }; } with { at [1] from derive { arithmetic [] }; }"
    `firstOnly "dsl.proof_failed"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn duplicate(value : nat) returns(nat) decreases(value) { return if (value > 0) { return duplicate(predecessor(value)); } else { return 0; }; } with { at [1] from truth; at [1] from truth; }"
    `duplicate "dsl.invalid_replacement"

end AutomaticEvidenceTests
