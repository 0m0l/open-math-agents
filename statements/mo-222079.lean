import Mathlib

/-!
Source: https://mathoverflow.net/questions/222079
Credit: @Kay0k1

For a curve target of genus h > 1, the unmarked virtual dimension vanishes exactly at the unramified genus. With Riemann-Hurwitz imposed, it equals total ramification. No virtual integration is claimed.
-/

namespace OMA.S_mo_222079

theorem main :
  ∀ g h d b : ℤ, 1 < h → 0 < d →
    2*g-2 = d*(2*h-2)+b →
    (1-3)*(1-g)+d*(2-2*h) = b ∧
    (b = 0 ↔ g = 1+d*(h-1)) ∧ (0 ≤ b → h ≤ g) := by
  sorry

end OMA.S_mo_222079
