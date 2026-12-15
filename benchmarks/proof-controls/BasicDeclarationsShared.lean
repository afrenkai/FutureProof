import FutureProof
import BenchmarkFixtures.DecisionTree
import BenchmarkFixtures.ProofAudit
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 0

namespace NativeDecisionTreeDeclarations

theorem branch7 : (forall input : Nat, input <= decisionNode7 input) := by
  intro input
  simp only [decisionNode7, Nat.add_zero]
  exact Nat.le_add_right input 1

theorem branch8 : (forall input : Nat, input <= decisionNode8 input) := by
  intro input
  simp only [decisionNode8, Nat.add_zero]
  exact Nat.le_add_right input 2

theorem branch9 : (forall input : Nat, input <= decisionNode9 input) := by
  intro input
  simp only [decisionNode9, Nat.add_zero]
  exact Nat.le_add_right input 3

theorem branch10 : (forall input : Nat, input <= decisionNode10 input) := by
  intro input
  simp only [decisionNode10, Nat.add_zero]
  exact Nat.le_add_right input 4

theorem branch11 : (forall input : Nat, input <= decisionNode11 input) := by
  intro input
  simp only [decisionNode11, Nat.add_zero]
  exact Nat.le_add_right input 5

theorem branch12 : (forall input : Nat, input <= decisionNode12 input) := by
  intro input
  simp only [decisionNode12, Nat.add_zero]
  exact Nat.le_add_right input 6

theorem branch13 : (forall input : Nat, input <= decisionNode13 input) := by
  intro input
  simp only [decisionNode13, Nat.add_zero]
  exact Nat.le_add_right input 7

theorem branch14 : (forall input : Nat, input <= decisionNode14 input) := by
  intro input
  simp only [decisionNode14, Nat.add_zero]
  exact Nat.le_add_right input 8

theorem branch6 : (forall input : Nat, input <= decisionNode6 input) := by
  intro input
  unfold decisionNode6
  split
  · exact branch13 input
  · exact branch14 input

theorem branch5 : (forall input : Nat, input <= decisionNode5 input) := by
  intro input
  unfold decisionNode5
  split
  · exact branch11 input
  · exact branch12 input

theorem branch4 : (forall input : Nat, input <= decisionNode4 input) := by
  intro input
  unfold decisionNode4
  split
  · exact branch9 input
  · exact branch10 input

theorem branch3 : (forall input : Nat, input <= decisionNode3 input) := by
  intro input
  unfold decisionNode3
  split
  · exact branch7 input
  · exact branch8 input

theorem branch2 : (forall input : Nat, input <= decisionNode2 input) := by
  intro input
  unfold decisionNode2
  split
  · exact branch5 input
  · exact branch6 input

theorem branch1 : (forall input : Nat, input <= decisionNode1 input) := by
  intro input
  unfold decisionNode1
  split
  · exact branch3 input
  · exact branch4 input

theorem branch0 : (forall input : Nat, input <= decisionNode0 input) := by
  intro input
  unfold decisionNode0
  split
  · exact branch1 input
  · exact branch2 input

theorem decisionTreeNative : forall input : Nat, input <= decisionNode0 input := branch0

end NativeDecisionTreeDeclarations
#audit_proof_control NativeDecisionTreeDeclarations.decisionTreeNative
