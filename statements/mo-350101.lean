import Mathlib

/-!
Source: https://mathoverflow.net/questions/350101
Credit: @Kay0k1

Explicit mesh-to-continuum error bound for the Atkinson approximation. For a monotone second moment I and total approximant F (main terms plus sums), endpoint certificates C log² and local oscillation D log² give constant 4C+D on cells with right endpoint at most the square of the left. No numerical endpoint or oscillation estimates supplied.
-/

namespace OMA.S_mo_350101

theorem main :
  ∀ (I F : ℝ → ℝ) (a t b C D : ℝ), Monotone I → 1 ≤ a → a ≤ t → t ≤ b → b ≤ a^2 →
    0 ≤ C → |I a - F a| ≤ C * (Real.log a)^2 → |I b - F b| ≤ C * (Real.log b)^2 →
    |F a - F t| ≤ D * (Real.log t)^2 → |F b - F t| ≤ D * (Real.log t)^2 →
    |I t - F t| ≤ (4*C + D) * (Real.log t)^2 := by
  sorry

end OMA.S_mo_350101
