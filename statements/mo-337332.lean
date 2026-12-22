import Mathlib

/-!
# Concentration for the exponential of a weighted Bernoulli sum

Source: MathOverflow question 337332 (https://mathoverflow.net/questions/337332).
For independent Bernoulli variables Xᵢ of mean p and signs aᵢ, let
S = c ∑ aᵢ Xᵢ and G = exp S. An upper deviation of G above its mean is
an upper deviation of S above log(EG + t). Hoeffding's inequality at that
threshold gives a bound for every nonnegative t.
-/

namespace OMA.S_mo_337332

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (X : Fin n → Ω → ℝ) (a : Fin n → ℝ) (p c t : ℝ),
      0 < n → c ≠ 0 → 0 ≤ t →
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) →
      (∀ i, (∫ ω, X i ω ∂μ) = p) →
      (∀ i, a i = 1 ∨ a i = -1) →
      let S := fun ω ↦ ∑ i, (c * a i) * X i ω
      let G := fun ω ↦ Real.exp (S ω)
      let m := ∑ i, (c * a i) * p
      let g := ∫ ω, G ω ∂μ
      μ.real {ω | t < G ω - g} ≤
        Real.exp (-(Real.log (g + t) - m)^2 / ((n : ℝ) * c^2 / 2)) := by
  sorry

end OMA.S_mo_337332
