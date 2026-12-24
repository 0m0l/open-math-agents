import Mathlib

/-!
Source: https://mathoverflow.net/questions/476350
Credit: @Kay0k1

One-dimensional divergence form: differentiable flux and nonvanishing differentiable coefficient recover a second derivative with an explicit formula. Pointwise classical case only.
-/

namespace OMA.S_mo_476350

theorem main :
  ∀ (u a : ℝ → ℝ) (x f b : ℝ), a x ≠ 0 → Continuous a → HasDerivAt a b x →
    HasDerivAt (fun y => a y * deriv u y) f x →
    HasDerivAt (deriv u) ((f*a x - a x*deriv u x*b)/(a x)^2) x := by
  sorry

end OMA.S_mo_476350
