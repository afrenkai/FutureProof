import Repair.HeaderInspection
import Repair.EvidenceCapture

open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace EvidencePlanningTests

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn partialCount(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return partialCount(value - 1) + 1; }; }"
  let holes := draft.nodes.filter (fun node => node.status == .open)
  let some evidence := draft.nodes.find? (fun node => node.path == #[1])
    | throwError "a body hole suppressed its independent recursion-proof task"
  unless holes.size == 2 && evidence.checks.size == 1 && evidence.goal == "((value - 1) < value)" &&
      evidence.status == .open && draft.nodes[draft.result]!.waitingOn == holes.map (·.index) do
    throwError "body and recursion-proof holes lost independent typed repair tasks: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn fork(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return fork(value - 1) + fork(value - 2); } else { return hole; }; }"
  unless draft.render.contains "One replacement must satisfy all 2 checks." &&
      draft.render.contains "((value - 1) < value)" && draft.render.contains "((value - 2) < value)" do
    throwError "the readable draft hid a shared replacement requirement"
  let sites := draft.nodes.filter (fun node => !node.checks.isEmpty)
  unless sites.size == 1 && sites[0]!.path == #[1] && sites[0]!.checks.size == 2 &&
      sites[0]!.checks.map (·.caseIndex) == #[0, 1] &&
      sites[0]!.checks.map (·.goal) == #["((value - 1) < value)", "((value - 2) < value)"] &&
      sites[0]!.checks.all (fun check => check.status == .open && check.prerequisites.isEmpty) do
    throwError "a shared recursion proof did not expose every call at one repair site: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn firstOnly(value : nat) returns(nat) decreases(value) using(proof { const first : ((value - 1) < value) from derive { arithmetic [] }; return first; }) { return if (value > 1) { return firstOnly(value - 1) + firstOnly(value - 2); } else { return 0; }; }"
  unless draft.nodes.any (fun node => node.status == .failed && node.path == #[1] &&
      node.checks.size == 2 && node.checks.any (fun check => check.status == .checked) &&
      node.checks.any (fun check => check.status == .failed && check.diagnostic.any
        (fun diagnostic => (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch"))) do
    throwError "a shared candidate that checks only the first call was accepted or hidden: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn nested(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return nested(nested(value - 1)); } else { return hole; }; }"
  let some evidence := draft.nodes.find? (fun node => node.path == #[1])
    | throwError "nested recursive calls lost the shared source proof"
  unless evidence.checks.size == 2 && evidence.checks[1]!.prerequisites == #[0] &&
      evidence.checks[1]!.status == .waiting && !evidence.parents.contains evidence.index &&
      !evidence.waitingOn.contains evidence.index do
    throwError "a nested proof prerequisite became a source dependency cycle: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn metric(value : nat) returns(nat) decreases((hole : nat)) using(hole) { return if (value equals 0) { return 0; } else { return metric(value - 1); }; }"
  let measure := draft.nodes.filter (fun node => node.status == .open)
  unless measure.size == 1 && measure[0]!.path == #[2] &&
      draft.nodes.any (fun node => !node.checks.isEmpty && node.status == .waiting &&
        node.waitingOn.contains measure[0]!.index) do
    throwError "a recursion proof did not retain its pending measure prerequisite: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "mutual { fn left(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return right(value - 1) + right(value - 2); } else { return hole; }; } fn right(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return left(value - 1); }; } }"
  let left := draft.nodes.filter (fun node => node.path == #[0, 1])
  let right := draft.nodes.filter (fun node => node.path == #[1, 1])
  unless left.size == 1 && left[0]!.checks.size == 2 && right.size == 1 && right[0]!.checks.size == 1 &&
      (draft.nodes.filter (fun node => node.status == .open)).size == 4 do
    throwError "mutual functions lost a shared proof site, a call context, or a body task: {(toJson draft).compress}"

namespace Named
abbrev Step (value : Nat) := value - 1 < value
end Named

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn Named.count(value : nat) returns(nat) decreases(value) using(proof { const decreased : Step(value) from hole; return decreased; }) { return if (value equals 0) { return hole; } else { return count(value - 1) + 1; }; }"
  unless draft.nodes.any (fun node => node.path == #[1] && node.status == .open && node.checks.size == 1) &&
      !draft.nodes.any (fun node => node.diagnostic.any
        (fun diagnostic => (diagnostic.getObjValAs? String "code").toOption == some "dsl.unknown_name")) do
    throwError "a recursion proof lost its qualified declaration namespace: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn returned() returns(fn(value : nat) returns(nat)) decreases(value) using(hole) { return lambda (value : nat): if (value > 1) { return returned()(value - 1) + returned()(value - 2); } else { return hole; }; }"
  unless draft.nodes.any (fun node => node.path == #[1] && node.checks.size == 2 &&
      node.checks.all (fun check => check.context.any (fun fact => fact.name == "value" && fact.type == "nat") &&
        check.context.all (fun fact => fact.type != "Unit"))) do
    throwError "a returned function lost its native recursive-call contexts: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "mutual { fn Qualified.left(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return right(value - 1); }; } fn Qualified.right(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return left(value - 1); }; } }"
  unless draft.nodes.any (fun node => node.path == #[0, 1] && node.checks.size == 1) &&
      draft.nodes.any (fun node => node.path == #[1, 1] && node.checks.size == 1) do
    throwError "qualified mutual functions lost their evidence owners: {(toJson draft).compress}"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn generic(implicit element : Type, label : element, value : nat = 3) returns(nat) decreases(value) using(hole) { return if (value > 1) { return generic(label, value - 1) + generic(label, value - 2); } else { return hole; }; }"
  unless draft.nodes.any (fun node => node.path == #[1] && node.checks.size == 2 &&
      node.checks.all (fun check => check.context.any (fun fact => fact.name == "label"))) do
    throwError "implicit or default parameters changed a recursive proof context: {(toJson draft).compress}"

proof_fill
fn genericProof(implicit element : Type, label : element, value : nat = 3) returns(nat)
    decreases(value) using(proof {
      const copied : element from label;
      return hole;
    }) {
  return if (value > 1) { return genericProof(label, value - 1) + genericProof(label, value - 2); } else { return hole; };
} with { at [0, 1, 0] from 0; at [1] from derive { arithmetic [] }; }
#check_proof_axioms genericProof

proof_theorem genericProofComputes() returns(genericProof("label", 4) equals 0) {
  return derive { simplify goal [genericProof] };
}
#check_proof_axioms genericProofComputes

proof_fill
fn count(value : nat) returns(nat) decreases(value) using(hole) {
  return if (value equals 0) { return hole; } else { return count(value - 1) + 1; };
} with { at [0, 0, 0] from 0; at [1] from derive { arithmetic [] }; }
#check_proof_axioms count

proof_theorem countIdentity() returns(forall (value : nat), count(value) equals value) {
  return derive { induction { simplify goal [count] } };
}
#check_proof_axioms countIdentity

proof_fill
fn fork(value : nat) returns(nat) decreases(value) using(hole) {
  return if (value > 1) { return fork(value - 1) + fork(value - 2); } else { return hole; };
} with { at [0, 1, 0] from 1; at [1] from derive { arithmetic [] }; }
#check_proof_axioms fork

proof_theorem forkComputes() returns(fork(5) equals 8) {
  return derive { simplify goal [fork] };
}
#check_proof_axioms forkComputes

run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_fill fn incomplete(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return incomplete(value - 1); }; } with { at [1] from derive { arithmetic [] }; }"
    `incomplete "dsl.unresolved_hole"
  DeclarationPlanningTests.rejectsText
    "proof_fill fn wrongSecond(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return wrongSecond(value - 1) + wrongSecond(value - 2); } else { return 0; }; } with { at [1] from proof { const first : ((value - 1) < value) from derive { arithmetic [] }; return first; }; }"
    `wrongSecond "dsl.type_mismatch"

end EvidencePlanningTests
