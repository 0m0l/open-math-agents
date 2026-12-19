import Mathlib

/-!
# Concentration of sums of powers of independent random variables

Source: https://mathoverflow.net/questions/130207
Credit: @romechenko

The sum is centered at its own expectation. The input tail may be
exponential or Gaussian. The bound has a quadratic exponent for
small deviations and a stretched-exponential exponent for large
ones. A single fourth power of a standard normal already exhibits
the square-root exponent in the large-deviation regime.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_130207

noncomputable def centeredPowerSum {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) (X : Fin n → Ω → ℝ) (p : ℕ) (ω : Ω) : ℝ :=
  ∑ i, (|X i ω| ^ p - ∫ x, |X i x| ^ p ∂μ)

theorem main :
    (∀ (q p : ℕ), (q = 1 ∨ q = 2) → 2 ≤ p →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (n : ℕ) (X : Fin n → Ω → ℝ) (K : ℝ),
          0 < n → 0 < K → (∀ i, Measurable (X i)) → iIndepFun X μ →
          (∀ i, ∀ u : ℝ, 0 < u →
            (μ {ω | u < |X i ω|}).toReal ≤ Real.exp (1 - (u / K) ^ q)) →
          ∀ t : ℝ, 0 < t →
            (μ {ω | t < |centeredPowerSum μ X p ω|}).toReal ≤
              2 * Real.exp (-c * min
                (t ^ 2 / ((n : ℝ) * K ^ (2 * p)))
                ((t / K ^ p) ^ ((q : ℝ) / (p : ℝ))))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 1 ≤ t →
        c * Real.exp (-C * Real.sqrt t) ≤
          ((gaussianReal 0 1) {x : ℝ | t < x ^ 4 - 3}).toReal) := by
  sorry

end OMA.S_mo_130207
