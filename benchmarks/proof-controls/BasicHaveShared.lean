import FutureProof
import BenchmarkFixtures.DecisionTree
import BenchmarkFixtures.ProofAudit
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 0

theorem decisionTreeNative : forall input : Nat, input <= decisionNode0 input := by
  have branch7 : (forall input : Nat, input <= decisionNode7 input) := by
    intro input
    simp only [decisionNode7, Nat.add_zero]
    exact Nat.le_add_right input 1
  have branch8 : (forall input : Nat, input <= decisionNode8 input) := by
    intro input
    simp only [decisionNode8, Nat.add_zero]
    exact Nat.le_add_right input 2
  have branch9 : (forall input : Nat, input <= decisionNode9 input) := by
    intro input
    simp only [decisionNode9, Nat.add_zero]
    exact Nat.le_add_right input 3
  have branch10 : (forall input : Nat, input <= decisionNode10 input) := by
    intro input
    simp only [decisionNode10, Nat.add_zero]
    exact Nat.le_add_right input 4
  have branch11 : (forall input : Nat, input <= decisionNode11 input) := by
    intro input
    simp only [decisionNode11, Nat.add_zero]
    exact Nat.le_add_right input 5
  have branch12 : (forall input : Nat, input <= decisionNode12 input) := by
    intro input
    simp only [decisionNode12, Nat.add_zero]
    exact Nat.le_add_right input 6
  have branch13 : (forall input : Nat, input <= decisionNode13 input) := by
    intro input
    simp only [decisionNode13, Nat.add_zero]
    exact Nat.le_add_right input 7
  have branch14 : (forall input : Nat, input <= decisionNode14 input) := by
    intro input
    simp only [decisionNode14, Nat.add_zero]
    exact Nat.le_add_right input 8
  have branch6 : (forall input : Nat, input <= decisionNode6 input) := by
    intro input
    unfold decisionNode6
    split
    · exact branch13 input
    · exact branch14 input
  have branch5 : (forall input : Nat, input <= decisionNode5 input) := by
    intro input
    unfold decisionNode5
    split
    · exact branch11 input
    · exact branch12 input
  have branch4 : (forall input : Nat, input <= decisionNode4 input) := by
    intro input
    unfold decisionNode4
    split
    · exact branch9 input
    · exact branch10 input
  have branch3 : (forall input : Nat, input <= decisionNode3 input) := by
    intro input
    unfold decisionNode3
    split
    · exact branch7 input
    · exact branch8 input
  have branch2 : (forall input : Nat, input <= decisionNode2 input) := by
    intro input
    unfold decisionNode2
    split
    · exact branch5 input
    · exact branch6 input
  have branch1 : (forall input : Nat, input <= decisionNode1 input) := by
    intro input
    unfold decisionNode1
    split
    · exact branch3 input
    · exact branch4 input
  have branch0 : (forall input : Nat, input <= decisionNode0 input) := by
    intro input
    unfold decisionNode0
    split
    · exact branch1 input
    · exact branch2 input
  exact branch0
#audit_proof_control decisionTreeNative
