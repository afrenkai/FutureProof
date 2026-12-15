import BenchmarkFixtures.ProofAudit
import BenchmarkFixtures.ProofTiming
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

#proof_timer_start
theorem kernelControl : (List.range 24000).length = 24000 := by decide +kernel
#proof_timer_finish
#audit_proof_control kernelControl
