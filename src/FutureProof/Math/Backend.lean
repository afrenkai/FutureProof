module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FutureProof.Calculus

theorem secondProductRule (h test : ℝ → ℝ) (position : ℝ)
    (hSmooth : Differentiable ℝ h) (testSmooth : Differentiable ℝ test)
    (hTwice : DifferentiableAt ℝ (deriv h) position)
    (testTwice : DifferentiableAt ℝ (deriv test) position) :
    deriv (deriv (fun point => h point * test point)) position =
      deriv (deriv h) position * test position +
        2 * deriv h position * deriv test position +
        h position * deriv (deriv test) position := by
  have productRule : deriv (fun point => h point * test point) =
      fun point => deriv h point * test point + h point * deriv test point :=
    funext (fun point => deriv_fun_mul (hSmooth point) (testSmooth point))
  rw [productRule]
  have computed := ((hTwice.hasDerivAt.fun_mul (testSmooth position).hasDerivAt).fun_add
    ((hSmooth position).hasDerivAt.fun_mul testTwice.hasDerivAt)).deriv
  calc
    deriv (fun point => deriv h point * test point + h point * deriv test point) position =
        (deriv (deriv h) position * test position + deriv h position * deriv test position) +
          (deriv h position * deriv test position + h position * deriv (deriv test) position) := by
      simpa only [Pi.mul_apply, Pi.add_apply] using computed
    (deriv (deriv h) position * test position + deriv h position * deriv test position) +
        (deriv h position * deriv test position + h position * deriv (deriv test) position) =
      deriv (deriv h) position * test position +
        2 * deriv h position * deriv test position +
        h position * deriv (deriv test) position := by ring

theorem secondLogRule (h : ℝ → ℝ) (position : ℝ)
    (positive : ∀ point, 0 < h point) (smooth : Differentiable ℝ h)
    (twice : DifferentiableAt ℝ (deriv h) position) :
    deriv (deriv (fun point => Real.log (h point))) position =
      deriv (deriv h) position / h position - (deriv h position / h position) ^ 2 := by
  have logarithmRule : deriv (fun point => Real.log (h point)) =
      fun point => deriv h point / h point :=
    funext (fun point => deriv.log (smooth point) (ne_of_gt (positive point)))
  rw [logarithmRule,
    (twice.hasDerivAt.fun_div (smooth position).hasDerivAt (ne_of_gt (positive position))).deriv]
  field_simp [ne_of_gt (positive position)]

theorem positiveLogRule (field : ℝ → ℝ) (point : ℝ)
    (regular : DifferentiableAt ℝ field point) (positive : 0 < field point) :
    deriv (fun argument => Real.log (field argument)) point = deriv field point / field point :=
  deriv.log regular (ne_of_gt positive)

end FutureProof.Calculus
