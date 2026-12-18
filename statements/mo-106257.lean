import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_106257

/-- Hitting time of a subset. https://mathoverflow.net/questions/106257
A standard upper-bound technique is to bound the probability of surviving each
block conditional on having survived to the start of the block. This gives a
geometric upper bound on the expected time to hit the set. -/
theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : ℕ → Ω → (Fin n → ℤ)) (A : Set (Fin n → ℤ)),
    (∀ j, MeasurableSet {ω | X j ω ∈ A}) → (∀ ω, X 0 ω = 0) →
    ∀ (m : ℕ) (q : ℝ≥0∞), 0 < m → q < 1 →
    (∀ k, μ {ω | ∀ j < (k+1)*m, X j ω ∉ A} ≤
      q * μ {ω | ∀ j < k*m, X j ω ∉ A}) →
    (∫⁻ ω, sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} ∂μ) ≤
      (m : ℝ≥0∞) * (1-q)⁻¹ := by sorry

end OMA.S_mo_106257
