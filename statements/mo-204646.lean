import Mathlib

/-
Source: https://mathoverflow.net/questions/204646
Credit: @Kay0k1
Exact constant-mode classification for a cubic reaction with arbitrary linear coefficient a. The Bessel multiplier at frequency zero is one for every fractional exponent. Nonzero real constant solutions exist exactly for a below one. No nonconstant modes are treated.
-/

namespace OMA.S_mo_204646

theorem main :
  ∀ (s a : ℝ), 0 < s → s < 1 → (
    (∃ c : ℝ, c ≠ 0 ∧ (1 + (0 : ℝ)^2)^s * c = a*c+c^3) ↔ a < 1) := by
  sorry

end OMA.S_mo_204646
