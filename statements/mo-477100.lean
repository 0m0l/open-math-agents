import Mathlib

/-!
# The proposed whole-plane inverse kernel is not locally integrable

Source: https://mathoverflow.net/questions/477100/green-function-of-an-elliptic-operator

The question asks to construct a Poisson kernel from a displayed ordinary
whole-plane integral for an elliptic inverse. With the stated order-one
modified Bessel function and squared distance, that integral does not define
an inverse on test functions. The phase has unit modulus. The obstruction
holds at every point where the test function is nonzero, including a whole
subdisk for a smooth test supported inside the unit disk.

`besselKOne` is the standard real integral representation of the modified
Bessel function of the second kind at order one (DLMF 10.32.9).
-/

namespace OMA.S_mo_477100

open MeasureTheory Set
open scoped ContDiff

/-- The standard order-one modified Bessel function on its positive real arguments. -/
noncomputable def besselKOne (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * Real.cosh t) * Real.cosh t

/-- The kernel in the question, with its squared Euclidean distance and complex phase. -/
noncomputable def kernel (z w : ℂ) : ℂ :=
  (besselKOne (‖z - w‖ ^ 2) : ℂ) * Complex.exp (Complex.I * ((z * star w).im : ℂ))

theorem main :
    (∀ z : ℂ, ∀ f : ℂ → ℂ, ContinuousAt f z → f z ≠ 0 →
      ¬ Integrable (fun w => kernel z w * f w) volume) ∧
    (∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Function.support f ⊆ Metric.ball 0 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → f z = 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ¬ Integrable (fun w => kernel z w * f w) volume) := by
  sorry

end OMA.S_mo_477100
