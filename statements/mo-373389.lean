import Mathlib

/-!
Source: https://mathoverflow.net/questions/373389
Credit: @Kay0k1

Total oddness in coordinates for every odd prime: inversion on the nondegenerate alternating pairing forces determinant minus one, distinct from one. No modularity lifting.
-/

namespace OMA.S_mo_373389

theorem main :
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ a b c d u : ZMod p, u ≠ 0 →
    a * d * u - c * b * u = -u → a*d-b*c = -1 ∧ a*d-b*c ≠ 1 := by
  sorry

end OMA.S_mo_373389
