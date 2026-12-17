import Mathlib

/-!
# Rational approximations to π

Source: https://mathoverflow.net/questions/99300
Credit: @webiumsk
-/

namespace OMA.S_mo_99300

theorem main : ∀ c : ℝ, 0 < c → ∃ p q : ℤ, q ≠ 0 ∧
    |Real.pi - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ 2 := by
  sorry

end OMA.S_mo_99300
