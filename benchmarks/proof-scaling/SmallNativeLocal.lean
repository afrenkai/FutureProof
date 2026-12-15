import BenchmarkFixtures.SmallDecisionTree
import BenchmarkFixtures.ProofAudit
import BenchmarkFixtures.ProofTiming

open SmallTree
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 0

#proof_timer_start

namespace MatchedDecisionTreeHave

theorem decisionTreeNative : forall input : Nat, input <= decisionNode0 input := by
  have branch7 : (forall input : Nat, input <= decisionNode7 input) :=
    fun input => by
      simp [decisionNode7, Nat.add_zero, Nat.le_add_right, *]

  have branch8 : (forall input : Nat, input <= decisionNode8 input) :=
    fun input => by
      simp [decisionNode8, Nat.add_zero, Nat.le_add_right, *]

  have branch9 : (forall input : Nat, input <= decisionNode9 input) :=
    fun input => by
      simp [decisionNode9, Nat.add_zero, Nat.le_add_right, *]

  have branch10 : (forall input : Nat, input <= decisionNode10 input) :=
    fun input => by
      simp [decisionNode10, Nat.add_zero, Nat.le_add_right, *]

  have branch11 : (forall input : Nat, input <= decisionNode11 input) :=
    fun input => by
      simp [decisionNode11, Nat.add_zero, Nat.le_add_right, *]

  have branch12 : (forall input : Nat, input <= decisionNode12 input) :=
    fun input => by
      simp [decisionNode12, Nat.add_zero, Nat.le_add_right, *]

  have branch13 : (forall input : Nat, input <= decisionNode13 input) :=
    fun input => by
      simp [decisionNode13, Nat.add_zero, Nat.le_add_right, *]

  have branch14 : (forall input : Nat, input <= decisionNode14 input) :=
    fun input => by
      simp [decisionNode14, Nat.add_zero, Nat.le_add_right, *]

  have branch6 : (forall input : Nat, input <= decisionNode6 input) :=
    fun input =>
      if selected : input < 70 then by
        simp [decisionNode6, branch13, selected, *]
      else by
        simp [decisionNode6, branch14, selected, *]

  have branch5 : (forall input : Nat, input <= decisionNode5 input) :=
    fun input =>
      if selected : input < 60 then by
        simp [decisionNode5, branch11, selected, *]
      else by
        simp [decisionNode5, branch12, selected, *]

  have branch4 : (forall input : Nat, input <= decisionNode4 input) :=
    fun input =>
      if selected : input < 50 then by
        simp [decisionNode4, branch9, selected, *]
      else by
        simp [decisionNode4, branch10, selected, *]

  have branch3 : (forall input : Nat, input <= decisionNode3 input) :=
    fun input =>
      if selected : input < 40 then by
        simp [decisionNode3, branch7, selected, *]
      else by
        simp [decisionNode3, branch8, selected, *]

  have branch2 : (forall input : Nat, input <= decisionNode2 input) :=
    fun input =>
      if selected : input < 30 then by
        simp [decisionNode2, branch5, selected, *]
      else by
        simp [decisionNode2, branch6, selected, *]

  have branch1 : (forall input : Nat, input <= decisionNode1 input) :=
    fun input =>
      if selected : input < 20 then by
        simp [decisionNode1, branch3, selected, *]
      else by
        simp [decisionNode1, branch4, selected, *]

  have branch0 : (forall input : Nat, input <= decisionNode0 input) :=
    fun input =>
      if selected : input < 10 then by
        simp [decisionNode0, branch1, selected, *]
      else by
        simp [decisionNode0, branch2, selected, *]

  exact branch0

end MatchedDecisionTreeHave
#proof_timer_finish
#audit_proof_control MatchedDecisionTreeHave.decisionTreeNative
