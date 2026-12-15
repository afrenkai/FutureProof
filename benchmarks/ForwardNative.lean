module

public import FutureProof.Forward

@[expose] public section

open FutureProof DHT
namespace FutureProof

theorem forwardTransportNative (drift sigma density : Surface) (time position : ℝ)
    (positive : ∀ point : ℝ, 0 < density time point)
    (regularDrift : DifferentiableAt ℝ (fun point => product drift density time point) position)
    (regularDiffusion : DifferentiableAt ℝ (fun point =>
      spaceDerivative (product (diffusivity sigma) density) time point) position)
    (forward : timeDerivative density time position =
      forwardDiffusion drift sigma density time position) :
    timeDerivative density time position =
      -spaceDerivative (product (velocity drift sigma density) density) time position := by
  have forwardFlux : forwardDiffusion drift sigma density time position =
      -spaceDerivative (flux drift sigma density) time position := by
    have negateDifference {first second : ℝ} : -first + second = -(first - second) := by ring
    exact Eq.trans negateDifference (congrArg Neg.neg (deriv_sub regularDrift regularDiffusion).symm)
  have transportedFlux : (fun point => product (velocity drift sigma density) density time point) =
      (fun point => flux drift sigma density time point) := by
    funext point
    exact div_mul_cancel₀ (flux drift sigma density time point) (ne_of_gt (positive point))
  rw [forward, forwardFlux]
  exact congrArg (fun field : ℝ → ℝ => -deriv field position) transportedFlux.symm

#check_proof_axioms forwardTransportNative

end FutureProof
