import Backend.Arithmetic
open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace MeasuredRecursionTests

fn countdown(value : nat) returns(nat) decreases(value) {
  return if (value equals 0) { return 0; } else { return countdown(value - 1) + 1; };
}
#check_proof_axioms countdown

fn withEvidence(value : nat) returns(nat) decreases(value) using(derive { arithmetic [] }) {
  return if (value equals 0) { return 0; } else { return withEvidence(value - 1) + 1; };
}
#check_proof_axioms withEvidence

fn listSum(values : list[nat]) returns(nat) decreases structurally(values) {
  return match (values) {
    case [] { return 0; }
    case [head, *tail] { return head + listSum(tail); }
  };
}
#check_proof_axioms listSum

fn factory() returns(fn(value : nat) returns(nat)) decreases(value) {
  return lambda (value : nat):
    if (value equals 0) { return 0; } else { return factory()(value - 1) + 1; };
}
#check_proof_axioms factory

fn deferred(value : nat) returns(fn() returns(nat)) decreases(value) {
  return lambda:
    if (value equals 0) { return 0; } else { return deferred(value - 1)() + 1; };
}
#check_proof_axioms deferred

fn typedLength(implicit element : Type, values : list[element]) returns(nat) decreases structurally(values) {
  return match (values) {
    case [] { return 0; }
    case [head, *tail] { return typedLength(tail) + 1; }
  };
}
#check_proof_axioms typedLength

fn withDefault(value : nat, offset : nat = 2) returns(nat) decreases(value) {
  return if (value equals 0) { return offset; } else { return withDefault(value - 1, offset) + 1; };
}
#check_proof_axioms withDefault

fn shadowed(value : str) returns(fn(value : nat) returns(nat)) decreases(value) {
  return lambda (value : nat):
    if (value equals 0) { return 0; } else { return shadowed("again")(value - 1) + 1; };
}
#check_proof_axioms shadowed

fn lexicographic(left : nat, right : nat) returns(nat) decreases(tuple(left, right)) {
  return if (right equals 0) {
    return if (left equals 0) { return 0; } else { return lexicographic(left - 1, 2) + 1; };
  } else { return lexicographic(left, right - 1) + 1; };
}
#check_proof_axioms lexicographic

proof_theorem countdownIdentity() returns(forall (value : nat), countdown(value) equals value) {
  return derive { induction { simplify goal [countdown] } };
}
#check_proof_axioms countdownIdentity

proof_theorem examples() returns(
    countdown(4) equals 4 and withEvidence(4) equals 4 and listSum([1, 2, 3]) equals 6 and
    factory()(4) equals 4 and deferred(4)() equals 4 and typedLength([1, 2, 3]) equals 3 and
    withDefault(4) equals 6 and shadowed("start")(4) equals 4 and lexicographic(2, 1) equals 7) {
  return derive { simplify [countdown, withEvidence, listSum, factory, deferred, typedLength, withDefault, shadowed, lexicographic] };
}
#check_proof_axioms examples

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn measuredDraft(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return hole; } else { return measuredDraft(value - 1) + 1; }; }"
  unless !draft.complete && draft.nodes.any (fun node => node.status == .open && node.goal == "nat") do
    throwError "a measured recursive draft lost its typed body hole"
  let finished ← DeclarationPlanningTests.inspectText
    "fn finishedMeasured(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return 0; } else { return finishedMeasured(value - 1) + 1; }; }"
  unless finished.complete && finished.declarationChecked do
    throwError "a completed measured function failed final checking: {(toJson finished).compress}"

proof_fill
fn repaired(value : nat) returns(nat) decreases(value) using(derive { arithmetic [] }) {
  return if (value equals 0) { return hole; } else { return repaired(value - 1) + 1; };
} with { at [0, 0, 0] from 0; }

proof_theorem repairedWorks() returns(repaired(3) equals 3) {
  return derive { simplify [repaired] };
}
#check_proof_axioms repairedWorks


run_cmd Command.withScope (fun scope => {scope with opts := Elab.async.set scope.opts false}) do
  DeclarationPlanningTests.rejectsText
    "fn never(value : nat) returns(nat) decreases(value) { return never(value); }" `never "dsl.termination"
  DeclarationPlanningTests.rejectsText
    "fn grows(value : nat) returns(nat) decreases(value) { return grows(value + 1); }" `grows "dsl.proof_failed"
  DeclarationPlanningTests.rejectsText
    "fn invalidStructural(value : nat) returns(nat) decreases structurally(value + 1) { return invalidStructural(value); }"
    `invalidStructural "dsl.recursion_measure"
  DeclarationPlanningTests.rejectsText
    "fn falseProof(value : nat) returns(nat) decreases(value) using(truth) { return if (value equals 0) { return 0; } else { return falseProof(value - 1); }; }"
    `falseProof "dsl.type_mismatch"
  DeclarationPlanningTests.rejectsText
    "fn unknownMeasure(value : nat) returns(nat) decreases(missing) { return unknownMeasure(value); }"
    `unknownMeasure "dsl.unknown_name"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn invalidRepair(value : nat) returns(nat) decreases(value) { return hole; } with { return from invalidRepair(value); }"
    `invalidRepair "dsl.termination"

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn missingEvidence(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return 0; } else { return missingEvidence(value - 1); }; }"
  let some decrease := draft.nodes.find? (fun node => node.path == #[1])
    | throwError "a decrease proof hole has no repair node"
  unless !draft.complete && !draft.declarationChecked && decrease.status == .open &&
      decrease.goal == "((value - 1) < value)" && decrease.repairKind == "proofHole" &&
      decrease.context.any (fun fact => fact.name == "value" && fact.type == "nat") &&
      draft.nodes[draft.result]!.waitingOn == #[decrease.index] do
    throwError "a decrease proof hole lost its expected type, context, or declaration dependency"
  let unknown ← DeclarationPlanningTests.inspectText
    "fn unknownEvidence(value : nat) returns(nat) decreases(value) using(missingProof) { return if (value equals 0) { return 0; } else { return unknownEvidence(value - 1); }; }"
  unless unknown.nodes.any (fun node => node.path == #[1] && node.status == .failed && node.goal == "((value - 1) < value)") do
    throwError "an unknown decrease proof lost its expected type"
  let nested ← DeclarationPlanningTests.inspectText
    "fn nestedEvidence(value : nat) returns(nat) decreases(value) using(proof { solve positive : 0 < value from hole; return derive { arithmetic [positive] }; }) { return if (value equals 0) { return 0; } else { return nestedEvidence(value - 1); }; }"
  unless nested.nodes.any (fun node => node.path == #[1] && node.status == .open && node.goal == "(0 < value)" && node.repairKind == "proofHole") do
    throwError "a nested decrease proof hole was confused with the whole proof: {(toJson nested).compress}"
  let broken ← DeclarationPlanningTests.inspectText
    "fn brokenEvidence(value : nat) returns(nat) decreases(value) using(truth) { return if (value equals 0) { return 0; } else { return brokenEvidence(value - 1); }; }"
  unless broken.nodes.any (fun node => node.path == #[1] && node.status == .failed && node.goal == "((value - 1) < value)") do
    throwError "a bad decrease proof lost its typed repair site"

proof_fill
fn repairedEvidence(value : nat) returns(nat) decreases(value) using(hole) {
  const increment : nat from 1;
  return if (value equals 0) { return 0; } else { return repairedEvidence(value - 1) + increment; };
} with { at [2] from derive { arithmetic [] }; }
#check_proof_axioms repairedEvidence

proof_fill
fn repairedBadEvidence(value : nat) returns(nat) decreases(value) using(truth) {
  return if (value equals 0) { return 0; } else { return repairedBadEvidence(value - 1) + 1; };
} with { at [1] from derive { arithmetic [] }; }
#check_proof_axioms repairedBadEvidence

proof_fill
fn repairedNestedEvidence(value : nat) returns(nat) decreases(value) using(proof {
  solve positive : 0 < value from hole;
  return derive { arithmetic [positive] };
}) {
  return if (value equals 0) { return 0; } else { return repairedNestedEvidence(value - 1) + 1; };
} with { at [1] from derive { arithmetic [] }; }
#check_proof_axioms repairedNestedEvidence

proof_theorem evidenceRepairsWork() returns(
    repairedEvidence(3) equals 3 and repairedBadEvidence(3) equals 3 and repairedNestedEvidence(3) equals 3) {
  return derive { simplify [repairedEvidence, repairedBadEvidence, repairedNestedEvidence] };
}
#check_proof_axioms evidenceRepairsWork

end MeasuredRecursionTests
