import Mathlib
/-! Precise asymptotics for moments of order statistics of normal distribution: exact quasi-range law. https://mathoverflow.net/questions/439555 -/
namespace OMA.S_mo_439555
open MeasureTheory ProbabilityTheory Set
/-- The tail event: one observation exceeds every other observation by more than t. -/
def gapTail (n : ℕ) (t : ℝ) : Set (Fin (n+1) → ℝ) := {x | ∃ i, ∀ j, j ≠ i → t < x i - x j}

theorem main : ∀ (n : ℕ), 0 < n → ∀ t : ℝ, 0 ≤ t →
  let μ := gaussianReal 0 1
  Measure.pi (fun _ : Fin (n+1) => μ) (gapTail n t) = (n+1 : ℕ) * ∫⁻ z, (μ (Iio (z-t)))^n ∂μ := by sorry
end OMA.S_mo_439555
