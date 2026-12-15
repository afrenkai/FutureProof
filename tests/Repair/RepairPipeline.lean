import Repair.DeclarationPlanning

open Lean Elab Term Meta FutureProof DeclarationPlanningTests

namespace RepairPipelineTests

#check_proof_replacements "at [0] from 3;"
#check_proof_replacements "at [0] from \"by any race\";"

proof_theorem checked() returns(True) { return True.intro; }
#check_proof_axioms checked

proof_fill
proof_theorem compactRepair() : True := proof {
  const evidence : True from hole;
  evidence
} with { evidence from True.intro; }
#check_proof_axioms compactRepair

proof_stage diagonal (sameValue : ∀ n : Nat, n = n) : 7 = 7 := sameValue 7
run_cmd do
  rejectsText "proof_finish diagonal := by sorry" `diagonal "dsl.incomplete_proof"
proof_finish diagonal := by intro n; rfl
#check_proof_axioms diagonal

proof_stage bounds (lo : 2 ≤ 5) (hi : 5 ≤ 8) : 2 ≤ 8 := Nat.le_trans lo hi
proof_try bounds with { lo := by omega; }
proof_finish bounds := by omega
#check_proof_axioms bounds

proof_stage
proof_theorem stagedPair(p : prop, q : prop, hp : p, hq : q) : p and q := proof {
  first : p;
  second : q;
  joined : p and q := both(first, second);
  joined
}
/-- error: short proof_finish requires exactly one open input -/
#guard_msgs in
proof_finish stagedPair := True.intro

/-- error: expected a named staged input -/
#guard_msgs in
proof_finish stagedPair with { return from True.intro; }

run_cmd do
  rejectsText "proof_finish stagedPair with { first from hq; second from hp; }" `stagedPair "dsl.type_mismatch"

proof_finish stagedPair with { second from hq; first from hp; }
#check_proof_axioms stagedPair

proof_stage
proof_theorem retained(p : prop, q : prop, hp : p, hq : q) : p and q := proof {
  fixed : p := hp;
  first : p;
  second : q := hole;
  joined : p and q := both(first, second);
  joined
}
proof_try retained with { first from fixed; second from hp; }

/-- error: missing staged input: second -/
#guard_msgs in
proof_finish retained with {}

/-- error: duplicate or already checked input: first -/
#guard_msgs in
proof_try retained with { first from hp; }

proof_finish retained with { second from hq; }
#check_proof_axioms retained

proof_stage
proof_theorem discovered() : True := proof {
  fixed : True := True.intro;
  missed : True := 3;
  missed
}
proof_try discovered with { missed from fixed; }
proof_finish discovered with {}
#check_proof_axioms discovered

/-- error: unknown staged theorem -/
#guard_msgs in
proof_finish missingStage with { first from True.intro; }

proof_fill
proof_theorem paired(p : prop, q : prop, hp : p, hq : q) : p and q := proof {
  left : p;
  right : q := hp;
  both(left, right)
} with { right from hq; left from hp; }
#check_proof_axioms paired

run_cmd do
  let pending ← inspectText "proof_theorem pending() : True := proof { fact : True; fact }"
  unless pending.nodes[0]!.status == .open && !pending.declarationChecked do
    throwError "a fact without evidence must remain an open obligation"
  let original ← inspectText "fn edited(value : nat) returns(nat) { return value; }"
  let changed ← inspectText "fn edited(value : str) returns(str) { return hole; }"
  let repaired ← inspectText "fn edited(value : str) returns(str) { return value; }"
  unless original.declarationChecked && repaired.declarationChecked &&
      !changed.complete && !changed.declarationChecked && changed.nodes[0]!.goal == "str" &&
      changed.nodes[0]!.context.any (fun fact => fact.name == "value" && fact.type == "str") do
    throwError "reinspecting an edited declaration reused obsolete evidence or context"

run_cmd do
  rejectsText "#check_proof_replacements \"\"" `empty "dsl.invalid_repair"
  rejectsText "#check_proof_replacements \"at [0] from sorry;\"" `unfinished "dsl.invalid_repair"
  rejectsText "#check_proof_replacements \"at [0] from derive { any { reflexive; } };\"" `search "dsl.invalid_repair"
  rejectsText "#check_proof_replacements \"at [0] from 3; } axiom forged : False\"" `injection "dsl.invalid_repair"
  rejectsText "#check_proof_axioms sorryAx" `untrusted "dsl.untrusted_axiom"

end RepairPipelineTests
