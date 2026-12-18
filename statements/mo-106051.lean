import Mathlib

/-! Source: https://mathoverflow.net/questions/106051 -/

namespace OMA.S_mo_106051

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The marginal means and variances do not determine the distribution
of a weighted sum of the largest observations. This holds already for
two observations and weight one on the largest. -/
theorem main :
    ∀ (μ : ℝ) (s t : ℝ≥0), 0 < s → 0 < t → s ≠ t →
      ∃ X Y₁ Y₂ : ℝ → ℝ,
        HasLaw X (gaussianReal μ (s^2)) (gaussianReal 0 1) ∧
        HasLaw Y₁ (gaussianReal μ (t^2)) (gaussianReal 0 1) ∧
        HasLaw Y₂ (gaussianReal μ (t^2)) (gaussianReal 0 1) ∧
        (gaussianReal 0 1) {z | μ < max (X z) (Y₁ z)} <
        (gaussianReal 0 1) {z | μ < max (X z) (Y₂ z)} := by sorry

end OMA.S_mo_106051
