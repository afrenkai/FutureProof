import FutureProof.Math

open FutureProof
noncomputable section

namespace RealCallTests

abbrev Surface := fn(ℝ, ℝ) returns(ℝ)

proof_theorem positiveImageIsNonzero(field : Surface, time : ℝ, position : ℝ,
    positive : 0 < field(time, position)) returns(field(time, position) ≠ 0) {
  return ne_of_gt(positive);
}

fn affine(field : Surface, time : ℝ, position : ℝ) returns(ℝ) {
  return 2 * field(time, position) + 1;
}

example (field : Surface) (time position : ℝ) :
    affine(field, time, position) = (2 : ℝ) * field(time, position) + 1 := rfl

#check_proof_axioms positiveImageIsNonzero

end RealCallTests
