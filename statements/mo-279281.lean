import Mathlib

/-!
# Inverting the cumulative probability function to find roots

Source: https://mathoverflow.net/questions/279281
Credit: @jaredwilder

READING CHOICES:
- The normal CDF is the normalized integral of exp(-u squared divided by two).
- The question permits arbitrary real coefficients, with positive tau for the square root.
- The author's update states a three-way root classification based on g at the critical point.
- The special normalization g uses coefficient a and displacement s.
- The critical point uses the author's formula and therefore requires a positive and s nonzero.
- Zeros are exact real zeros of g, and two means two distinct real solutions.
- The three-way classification is written in full, not only its easiest part.
-/

namespace OMA.S_mo_279281

noncomputable def Phi (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Iic z, Real.exp (-(u ^ 2) / 2)

noncomputable def g (a s x : ℝ) : ℝ :=
  a * Phi (-x + s) - Phi (-x)

noncomputable def critical (a s : ℝ) : ℝ :=
  (s ^ 2 / 2 - Real.log a) / s

/-- Three-way classification of zeros asserted in the question's update. -/
theorem main :
    ∀ a s : ℝ, 0 < a → s ≠ 0 →
      (0 < g a s (critical a s) → ∀ x : ℝ, g a s x ≠ 0) ∧
      (g a s (critical a s) = 0 →
        ∃ x : ℝ, g a s x = 0 ∧ ∀ y : ℝ, g a s y = 0 → y = x) ∧
      (g a s (critical a s) < 0 →
        ∃ x y : ℝ, x ≠ y ∧ g a s x = 0 ∧ g a s y = 0) := by
  sorry

end OMA.S_mo_279281
