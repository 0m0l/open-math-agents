import Mathlib

/-!
# Sharp weight threshold for a weighted half-derivative estimate

Source: https://mathoverflow.net/questions/436342

The post asks which nonnegative exponents β make the weighted L² estimate
hold uniformly on compactly supported smooth functions. Its author
conjectures in the comments that, for 0 < α ≤ 1, the infimum of admissible
β is α, leaving open whether the estimate holds at the infimum.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_436342

open MeasureTheory
open scoped ENNReal FourierTransform NNReal

/-- The Japanese bracket raised to the negative weight exponent. -/
noncomputable def weight (a x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-a / 2)

/-- The order-one-half Fourier multiplier in the 2π convention. -/
noncomputable def halfDerivative (f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ ↦ (Real.sqrt |2 * Real.pi * ξ| : ℂ) * (𝓕 f) ξ)

/-- The L² norm, valued in the extended nonnegative reals. -/
noncomputable def l2Norm (f : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm f 2 volume

/-- The set of exponents for which a constant works for all test functions. -/
def Admissible (a : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ C : ℝ≥0, 0 < C ∧
    ∀ f : ℝ → ℂ, ContDiff ℝ ⊤ f → HasCompactSupport f →
      l2Norm (fun x ↦ (weight b x : ℂ) * halfDerivative f x) ≤
        (C : ℝ≥0∞) * (l2Norm (deriv f) + l2Norm (fun x ↦ (weight a x : ℂ) * f x))}

theorem main : ∀ a : ℝ, 0 < a → a ≤ 1 → (Admissible a).Nonempty ∧ sInf (Admissible a) = a := by
  sorry

end OMA.S_mo_436342
