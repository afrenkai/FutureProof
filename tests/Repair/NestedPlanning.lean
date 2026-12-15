import Repair.Planning
import Backend.WorkerSupport

open Lean Elab Term Meta
open FutureProof FutureProof.Planning DraftTests

namespace NestedPlanningTests

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem nested(p : prop, hp : p) returns(p) {
    solve outer : p from proof { solve inner : p from hole; return inner; };
    return outer;
  }))
  unless !draft.complete && draft.nodes.size == 4 && draft.nodes[0]!.status == .waiting &&
      draft.nodes[0]!.waitingOn == #[2] && draft.nodes[2]!.path == #[0, 0, 0] &&
      draft.nodes[2]!.status == .open && draft.nodes[2]!.context.all (fun fact => fact.name != "outer") do
    throwError "nested proof hole context or dependency contract failed"

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem independent(p : prop, q : prop) returns(p and q) {
    solve left : p from proof { solve claim : p from hole; return claim; };
    solve right : q from proof { solve claim : q from hole; return claim; };
    return both(left, right);
  }))
  unless draft.nodes.size == 7 && draft.nodes[0]!.waitingOn == #[3] &&
      draft.nodes[1]!.waitingOn == #[5] && !draft.nodes[1]!.parents.contains 0 do
    throwError "placeholder contexts introduced false dependencies between independent holes"

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem branches(value : optional[nat]) returns(True) {
    return match (value) {
      case none { return hole; }
      case some(number) { solve inside : True from hole; return inside; }
    };
  }))
  let openNodes := draft.nodes.filter (fun node => node.status == .open)
  unless !draft.complete && openNodes.size == 2 &&
      openNodes.any (fun node => node.context.any (fun fact => fact.name == "number" && fact.type == "nat")) &&
      openNodes.any (fun node => node.context.all (fun fact => fact.name != "number")) do
    throwError "case branches did not retain separate contexts"

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem inline(p : prop, q : prop) returns(p and q) {
    return both(hole, hole);
  }))
  let openNodes := draft.nodes.filter (fun node => node.status == .open)
  unless !draft.complete && openNodes.size == 2 && openNodes.any (fun node => node.goal == "p") &&
      openNodes.any (fun node => node.goal == "q") && draft.nodes[0]!.waitingOn.size == 2 do
    throwError "inline holes lost their expected types"

run_cmd do
  let failed ← inspectSource (← `(command| proof_theorem failedInner() returns(True) {
    return proof { solve claim : True from 3; return claim; };
  }))
  unless !failed.complete && failed.nodes.any (fun node => node.status == .failed && node.name == "claim") do
    throwError "an invalid nested proof was accepted"
  let branch ← inspectSource (← `(command| proof_theorem badKernelBranch() returns(True) {
    return proof { return FutureProof.PlanTests.invalidKernelWitness; };
  }))
  unless !branch.complete && branch.nodes.any (fun node => node.status == .failed) do
    throwError "a kernel-invalid nested term was accepted"

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem fallback() returns(True) {
    return derive { any { using hole; using True.intro; } };
  }))
  unless draft.complete && draft.nodes.all (fun node => node.status == .checked) do
    throwError "an unfinished search alternative defeated a verified alternative"

proof_theorem distinctWorkerGoals() returns((17 equals 17) and (23 equals 23)) {
  solve left : 17 equals 17 from derive { reflexive };
  solve right : 23 equals 23 from derive { reflexive };
  return both(left, right);
}

proof_theorem distinctBatchGoals() returns((17 equals 17) and (23 equals 23)) {
  all { reflexive; reflexive; }
}

run_cmd FutureProof.WorkerTests.resetWorkers

set_option futureproof.maxWorkers 2 in
proof_fill
proof_theorem concurrentRepairs() returns(True and True) {
  solve left : True from hole;
  solve right : True from hole;
  return both(left, right);
} with { left from firstWorker; right from secondWorker; }

proof_fill
proof_theorem filledNested(p : prop, hp : p) returns(p) {
  solve outer : p from proof { solve inner : p from hole; return inner; };
  return outer;
} with { inner from hp; }

proof_fill
proof_theorem filledInline(p : prop, q : prop, hp : p, hq : q) returns(p and q) {
  return both(hole, hole);
} with { at [0, 0, 0] from hp; at [0, 1, 0] from hq; }

proof_fill
proof_theorem filledCases(value : optional[nat]) returns(value equals value) {
  return match (value) {
    case none { return hole; }
    case some(number) {
      solve claim : number equals number from hole;
      return congrArg(some, claim);
    }
  };
} with { at [0, 0, 0] from same(none); at [0, 1, 0] from same(number); }

proof_fill
proof_theorem filledFunction() returns(forall number : nat, number equals number) {
  return lambda (number : nat): proof { return hole; };
} with { at [0, 0, 0] from same(number); }

proof_fill
proof_theorem filledConditions(number : nat) returns((number equals 0) or not (number equals 0)) {
  return if (evidence : number equals 0) { return hole; }
    else { return hole; };
} with { at [0, 0, 0] from either_left(evidence); at [0, 1, 0] from either_right(evidence); }

proof_fill
proof_theorem sourceBytes() returns("éπ" equals "éπ") {
  const text = "éπ";
  solve identity : text equals text from hole;
  return identity;
} with { identity from same(text); }

proof_fill
proof_theorem untypedRepair() returns(3 equals 3) {
  const number = missingInput;
  return same(number);
} with { number from 3; }

proof_fill
proof_theorem numericInner(p : prop, hp : p) returns(p) {
  return proof { return hole; };
} with { at 1 from hp; }

proof_theorem escapedMarker(p : prop, «hole» : p) returns(p) { return «hole»; }

/-- error: [dsl.unresolved_hole] hole: A named proof hole has no solution.
Expected: False
Hint: Supply a solution for each hole, or inspect the unfinished draft with #proof_plan. -/
#guard_msgs in
set_option futureproof.inspectDraft true in
proof_fill
proof_theorem stillMissing() returns(False) { return hole; }
with {}

/-- error: [dsl.invalid_replacement] proof filling: A repair does not identify exactly one proof step.
Hint: Use a unique step name, at followed by its index, or return; supply each target once. -/
#guard_msgs in
proof_fill
proof_theorem overlapping(p : prop, hp : p) returns(p) {
  solve outer : p from proof { solve inner : p from hole; return inner; };
  return outer;
} with { outer from hp; inner from hp; }

run_cmd do
  for name in #[`NestedPlanningTests.concurrentRepairs, `NestedPlanningTests.distinctWorkerGoals, `NestedPlanningTests.distinctBatchGoals, `NestedPlanningTests.filledNested, `NestedPlanningTests.filledInline, `NestedPlanningTests.filledCases,
      `NestedPlanningTests.filledFunction, `NestedPlanningTests.filledConditions, `NestedPlanningTests.sourceBytes,
      `NestedPlanningTests.untypedRepair, `NestedPlanningTests.numericInner, `NestedPlanningTests.escapedMarker] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "a filled nested proof introduced an axiom"
  for name in #[`NestedPlanningTests.nested, `NestedPlanningTests.branches, `NestedPlanningTests.inline,
      `NestedPlanningTests.stillMissing, `NestedPlanningTests.overlapping] do
    if (← getEnv).contains name then throwError "inspection or a failed repair exported theorem {name}"

end NestedPlanningTests
