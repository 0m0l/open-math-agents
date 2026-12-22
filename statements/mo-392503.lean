import Mathlib

/-! Source: https://mathoverflow.net/questions/392503 -/

namespace OMA.S_mo_392503

open Set MeasureTheory

/-- The operator norm of the Hessian along the segment bounds the error of the first-order Taylor approximation. -/
theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (f : E → F) (x y : E) (M : ℝ), 0 ≤ M →
  (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • y)) →
  (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • y)‖ ≤ M) →
  ‖f (x + y) - f x - fderiv ℝ f x y‖ ≤ (M / 2) * ‖y‖ ^ 2 := by sorry

end OMA.S_mo_392503
