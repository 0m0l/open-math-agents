import Mathlib

/-! https://mathoverflow.net/questions/122615 asks why the shape derivative of the
regularized upper incomplete gamma function closely matches a normalized exponential.
We give a relative asymptotic throughout the central profile. Write the shape as r²
and the cutoff as r² exp(c(r)/r), where the standardized log cutoff has any finite
limit. The numerator and denominator of Q are the two gamma integrals, and the
comparison density is normalized over all positive shapes as in the question.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella -/
namespace OMA.S_mo_122615

open Filter MeasureTheory Set
open scoped Topology

noncomputable def Q (x l : ℝ) : ℝ :=
  (∫ t in Ioi l, t ^ (x - 1) * Real.exp (-t)) /
  (∫ t in Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-t))

noncomputable def weight (x l : ℝ) : ℝ :=
  Real.exp (-(x * Real.log x - x * Real.log l - x + l))

noncomputable def density (x l : ℝ) : ℝ := weight x l / ∫ y in Ioi 0, weight y l

noncomputable def cutoff (r c : ℝ) : ℝ := r ^ 2 * Real.exp (c / r)

theorem main : ∀ (c : ℝ → ℝ) (u : ℝ), Tendsto c atTop (𝓝 u) →
    Tendsto (fun r ↦ deriv (fun x ↦ Q x (cutoff r (c r))) (r ^ 2) /
      density (r ^ 2) (cutoff r (c r))) atTop (𝓝 1) := by sorry

end OMA.S_mo_122615

