import FutureProof
import BenchmarkFixtures.ProofAudit
import BenchmarkFixtures.ProofTiming
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

#proof_timer_start
proof_theorem kernelControl() returns((List.range(24000)).length equals 24000) {
  compute
}
#proof_timer_finish
#audit_proof_control kernelControl
