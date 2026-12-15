import FutureProof
import BenchmarkFixtures.DependentData
import BenchmarkFixtures.ProofAudit
import BenchmarkFixtures.ProofTiming
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open DataChain
open FutureProof

#proof_timer_start
proof_theorem dependentControl() returns(DataChain.final.count equals 208) {
  const stage0 : Packed from DataChain.seed;
  const stage1 : Packed from DataChain.grow(stage0);
  const stage2 : Packed from DataChain.grow(stage1);
  const stage3 : Packed from DataChain.grow(stage2);
  const stage4 : Packed from DataChain.grow(stage3);
  const stage5 : Packed from DataChain.grow(stage4);
  const stage6 : Packed from DataChain.grow(stage5);
  const stage7 : Packed from DataChain.grow(stage6);
  const stage8 : Packed from DataChain.grow(stage7);
  const checked : vec<nat, 208> from stage8.entries;
  return same(stage8.count);
}
#proof_timer_finish
#audit_proof_control dependentControl
