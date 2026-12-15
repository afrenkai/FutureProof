import FutureProof
import BenchmarkFixtures.SmallDecisionTree
import BenchmarkFixtures.ProofTiming
import BenchmarkFixtures.ProofAudit

open SmallTree

open FutureProof
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option futureproof.searchHeartbeats 0

#proof_timer_start

proof_theorem decisionTreeCorrect() returns(forall input : nat, input <= decisionNode0(input)) {
  solve branch7 : (forall input : nat, input <= decisionNode7(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode7, Nat.add_zero, Nat.le_add_right] };
  solve branch8 : (forall input : nat, input <= decisionNode8(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode8, Nat.add_zero, Nat.le_add_right] };
  solve branch9 : (forall input : nat, input <= decisionNode9(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode9, Nat.add_zero, Nat.le_add_right] };
  solve branch10 : (forall input : nat, input <= decisionNode10(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode10, Nat.add_zero, Nat.le_add_right] };
  solve branch11 : (forall input : nat, input <= decisionNode11(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode11, Nat.add_zero, Nat.le_add_right] };
  solve branch12 : (forall input : nat, input <= decisionNode12(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode12, Nat.add_zero, Nat.le_add_right] };
  solve branch13 : (forall input : nat, input <= decisionNode13(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode13, Nat.add_zero, Nat.le_add_right] };
  solve branch14 : (forall input : nat, input <= decisionNode14(input)) from lambda (input : nat):
    derive { simplify goal [decisionNode14, Nat.add_zero, Nat.le_add_right] };
  solve branch6 : (forall input : nat, input <= decisionNode6(input)) from lambda (input : nat):
    if (selected : input < 70) {
      return derive { simplify goal [decisionNode6, branch13, selected] };
    } else {
      return derive { simplify goal [decisionNode6, branch14, selected] };
    };
  solve branch5 : (forall input : nat, input <= decisionNode5(input)) from lambda (input : nat):
    if (selected : input < 60) {
      return derive { simplify goal [decisionNode5, branch11, selected] };
    } else {
      return derive { simplify goal [decisionNode5, branch12, selected] };
    };
  solve branch4 : (forall input : nat, input <= decisionNode4(input)) from lambda (input : nat):
    if (selected : input < 50) {
      return derive { simplify goal [decisionNode4, branch9, selected] };
    } else {
      return derive { simplify goal [decisionNode4, branch10, selected] };
    };
  solve branch3 : (forall input : nat, input <= decisionNode3(input)) from lambda (input : nat):
    if (selected : input < 40) {
      return derive { simplify goal [decisionNode3, branch7, selected] };
    } else {
      return derive { simplify goal [decisionNode3, branch8, selected] };
    };
  solve branch2 : (forall input : nat, input <= decisionNode2(input)) from lambda (input : nat):
    if (selected : input < 30) {
      return derive { simplify goal [decisionNode2, branch5, selected] };
    } else {
      return derive { simplify goal [decisionNode2, branch6, selected] };
    };
  solve branch1 : (forall input : nat, input <= decisionNode1(input)) from lambda (input : nat):
    if (selected : input < 20) {
      return derive { simplify goal [decisionNode1, branch3, selected] };
    } else {
      return derive { simplify goal [decisionNode1, branch4, selected] };
    };
  solve branch0 : (forall input : nat, input <= decisionNode0(input)) from lambda (input : nat):
    if (selected : input < 10) {
      return derive { simplify goal [decisionNode0, branch1, selected] };
    } else {
      return derive { simplify goal [decisionNode0, branch2, selected] };
    };
  return branch0;
}

#proof_timer_finish
#audit_proof_control decisionTreeCorrect
