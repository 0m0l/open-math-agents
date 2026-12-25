import Mathlib

/-!
Source: https://mathoverflow.net/questions/312742
Credit: @Kay0k1

Conditional character degrees for the rank-three action on singular points of minus type in dimension 16 over F2. Given the two nonconstant irreducible constituents, polar graph quadratic relation on them and trace zero, their degrees are forced. Does not construct the action or full table.
-/

namespace OMA.S_mo_312742

theorem main :
  ∀ r s f g : ℤ, r > s → r^2 + 66*r = 8127 → s^2 + 66*s = 8127 →
    1 + f + g = (2^7-1)*(2^8+1) → 2*(2^6-1)*(2^7+1) + r*f + s*g = 0 →
    r = 63 ∧ s = -129 ∧ f = 21844 ∧ g = 10794 := by
  sorry

end OMA.S_mo_312742
