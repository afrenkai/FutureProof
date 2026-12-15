import FutureProof
import Backend.PlanSupport

open Lean Elab Term Meta
open FutureProof FutureProof.Planning FutureProof.PlanTests

namespace DraftTests

def inspectSource (declaration : Syntax) : Command.CommandElabM Draft := do
  let source ← liftMacroM (parseSource declaration)
  FutureProof.Planning.inspectSource source

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem unfinished(p : prop, q : prop, hp : p, hq : q) returns (p and q) {
    solve left : p from hole;
    solve right : q from derive { reflexive };
    return both(left, right);
  }))
  unless !draft.complete && draft.schemaVersion == 3 && draft.result == 2 &&
      draft.nodes.size == 3 && draft.nodes[0]!.status == .open &&
      draft.nodes[1]!.status == .failed && draft.nodes[2]!.status == .waiting &&
      draft.nodes[2]!.parents == #[0, 1] && draft.nodes[2]!.waitingOn == #[0, 1] do
    throwError "draft status and dependency contract failed: {(toJson draft).compress}"
  unless draft.nodes[0]!.context.all (fun fact => fact.node.isNone) &&
      draft.nodes[1]!.context.any (fun fact => fact.name == "left" && fact.node == some 0) &&
      !draft.nodes[0]!.dependenciesComplete && draft.nodes[2]!.dependenciesComplete do
    throwError "draft lexical contexts or unknown dependency flags are incorrect"
  let some diagnostic := draft.nodes[1]!.diagnostic | throwError "missing repair diagnostic"
  let .ok code := diagnostic.getObjValAs? String "code" | throwError "missing DSL error code"
  unless code == "dsl.not_reflexive" do
    throwError "draft error was not reported in DSL terms"

run_cmd do
  let draft ← inspectSource (← `(command| proof_theorem dependentDraft() returns (True) {
    const count : nat from hole;
    const values : vec<nat, count> from hole;
    return True.intro;
  }))
  unless !draft.complete && draft.nodes[1]!.parents == #[0] &&
      draft.nodes[1]!.goal == "vec<nat, count>" && draft.nodes[2]!.status == .checked do
    throwError "dependent data holes were not preserved"
  let named ← inspectSource (← `(command| proof_theorem legacyHole(p : prop) returns (p) {
    solve claim : p from ?pendingClaim;
    return claim;
  }))
  unless named.nodes[0]!.status == .open do throwError "named holes were not recognized"
  let shadowed ← inspectSource (← `(command| proof_theorem shadowedType(Nat : prop) returns (Nat) { return hole; }))
  unless shadowed.goal == "Nat" && shadowed.nodes[0]!.context[0]!.name == "Nat" do
    throwError "a local name was confused with a primitive type"

run_cmd do
  let finished ← inspectSource (← `(command| proof_theorem completeDraft() returns (2 equals 2) { reflexive }))
  unless finished.complete && finished.nodes[0]!.status == .checked do throwError "complete proof was not recognized"
  let broken ← inspectSource (← `(command| proof_theorem badKernelDraft() returns (True) {
    solve claim : True from invalidKernelWitness;
    return claim;
  }))
  unless !broken.complete && broken.nodes[0]!.status == .failed do
    throwError "a kernel-invalid term was marked complete"

/-- info: Draft shortDraft: 1 step needs work.
Goal: p
0. return: p — needs a solution
   Available: p: prop -/
#guard_msgs in
#proof_plan
proof_theorem shortDraft(p : prop) returns (p) { return hole; }

run_cmd do
  if (← getEnv).contains `DraftTests.shortDraft then throwError "inspection exported an unfinished theorem"

proof_fill
proof_theorem repaired(p : prop, q : prop, hp : p, hq : q) returns (p and q) {
  solve left : p from hole;
  solve right : q from derive { reflexive };
  return both(left, right);
} with { left from hp; right from hq; }

proof_fill
proof_theorem mixedTargets(value : nat) returns (value equals value) {
  const target : nat from hole;
  solve identity : target equals target from hole;
  return hole;
} with { at 0 from value; identity from same(target); return from identity; }

universe u

proof_fill
proof_theorem polymorphic(element : Type u, value : element) returns (value equals value) {
  return hole;
} with { return from same(value); }

run_cmd do
  for name in #[`DraftTests.repaired, `DraftTests.mixedTargets, `DraftTests.polymorphic] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "a filled proof introduced an axiom"

/-- error: [dsl.unresolved_hole] hole: A named proof hole has no solution.
Expected: False
Hint: Supply a solution for each hole, or inspect the unfinished draft with #proof_plan. -/
#guard_msgs in
proof_theorem missing() returns (False) { return hole; }

/-- error: [dsl.invalid_replacement] proof filling: A repair does not identify exactly one proof step.
Hint: Use a unique step name, at followed by its index, or return; supply each target once. -/
#guard_msgs in
proof_fill
proof_theorem unknownTarget() returns (True) { return hole; }
with { absent from True.intro; }

/-- error: [dsl.invalid_replacement] proof filling: A repair does not identify exactly one proof step.
Hint: Use a unique step name, at followed by its index, or return; supply each target once. -/
#guard_msgs in
proof_fill
proof_theorem duplicateTarget() returns (True) { return hole; }
with { at 0 from True.intro; return from True.intro; }

/-- error: [dsl.type_mismatch] binding claim: The supplied value has the wrong type.
Expected: False
Received: True
Hint: Change the value or its type annotation; check function arguments and container elements. -/
#guard_msgs in
proof_fill
proof_theorem falseRepair() returns (False) {
  solve claim : False from hole;
  return claim;
} with { claim from True.intro; }

universe packageUniverse

struct GenericPackage where
  Element : Type packageUniverse

run_cmd do
  let complete ← inspectSource (← `(command| proof_theorem genericIdentity(package : GenericPackage)
      returns(package equals package) { return same(package); }))
  unless complete.complete && complete.declarationChecked do
    throwError "an inferred type universe was mistaken for an unresolved value"
  let unfinished ← inspectSource (← `(command| proof_theorem genericHole(package : GenericPackage)
      returns(package equals package) { return hole; }))
  unless !unfinished.complete && unfinished.nodes.size == 1 && unfinished.nodes[0]!.status == .open do
    throwError "universe generalization hid an actual proof hole"

end DraftTests
