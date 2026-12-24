import Mathlib

namespace OMA.S_mo_48717

/-- For hyperbolic triangle orbifolds with Conway signature `(p, q, r)` (`2 ≤ p ≤ q ≤ r`),
the orbifold Euler characteristic `1/p + 1/q + 1/r - 1` is at most `-1/42`, with equality
if and only if `(p, q, r) = (2, 3, 7)`; and for Escher's Circle Limit III signature `(3, 3, 4)`
the Euler characteristic is `-1/12`. -/
theorem main :
    (∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r →
      (1 : ℚ) / p + 1 / q + 1 / r < 1 →
      (1 : ℚ) / p + 1 / q + 1 / r - 1 ≤ -(1 : ℚ) / 42 ∧
      ((1 : ℚ) / p + 1 / q + 1 / r - 1 = -(1 : ℚ) / 42 ↔ p = 2 ∧ q = 3 ∧ r = 7)) ∧
    ((1 : ℚ) / 4 + 1 / 3 + 1 / 3 - 1 = -(1 : ℚ) / 12) := by
  sorry

end OMA.S_mo_48717
