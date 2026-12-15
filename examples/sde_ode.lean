module

public import FutureProof.Forward

@[expose] public section

open FutureProof DHT MeasureTheory
noncomputable section

namespace FutureProof

proof_theorem forwardTransport(drift : Surface, sigma : Surface, density : Surface,
    time : real, position : real,
    positive : forall point : real, 0 < density(time, point),
    regularDrift : differentiableAt(lambda point: product(drift, density)(time, point), position),
    regularDiffusion : differentiableAt(
      lambda point: spaceDerivative(product(diffusivity(sigma), density), time, point), position),
    forward : timeDerivative(density, time, position) equals
      forwardDiffusion(drift, sigma, density, time, position)) :
    timeDerivative(density, time, position) equals
      -spaceDerivative(product(velocity(drift, sigma, density), density), time, position) := proof {
  forwardFlux : forwardDiffusion(drift, sigma, density, time, position) equals
      -spaceDerivative(flux(drift, sigma, density), time, position) := (by
    have negateDifference {first second : ℝ} : -first + second = -(first - second) := by ring
    exact Eq.trans negateDifference (congrArg Neg.neg (deriv_sub regularDrift regularDiffusion).symm));
  transportedFlux : (fun point : ℝ =>
      product(velocity(drift, sigma, density), density)(time, point)) =
      (fun point : ℝ => flux(drift, sigma, density)(time, point)) := (by
    funext point
    exact div_mul_cancel₀ (flux(drift, sigma, density)(time, point)) (ne_of_gt (positive point)));
  by
    rw [forward, forwardFlux]
    exact congrArg (fun field : ℝ → ℝ => -deriv field position) transportedFlux.symm
}

#check_proof_axioms forwardTransport

end FutureProof
