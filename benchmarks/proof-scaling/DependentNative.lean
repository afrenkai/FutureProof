import BenchmarkFixtures.DependentData
import BenchmarkFixtures.ProofAudit
import BenchmarkFixtures.ProofTiming
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open DataChain

#proof_timer_start
theorem dependentControl : DataChain.final.count = 208 := by
  let stage0 : Packed := DataChain.seed
  let stage1 : Packed := DataChain.grow stage0
  let stage2 : Packed := DataChain.grow stage1
  let stage3 : Packed := DataChain.grow stage2
  let stage4 : Packed := DataChain.grow stage3
  let stage5 : Packed := DataChain.grow stage4
  let stage6 : Packed := DataChain.grow stage5
  let stage7 : Packed := DataChain.grow stage6
  let stage8 : Packed := DataChain.grow stage7
  let checked : Vector Nat 208 := stage8.entries
  exact Eq.refl stage8.count
#proof_timer_finish
#audit_proof_control dependentControl
