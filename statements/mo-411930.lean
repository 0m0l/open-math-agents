import Mathlib

/-!
Source: https://mathoverflow.net/questions/411930
Credit: @Kay0k1

Nonidentifiability from moments through order three: two distinct symmetric empirical spectral laws of four by four real diagonal matrices. No plot is present in the supplied text; no identification of the pictured law is claimed.
-/

namespace OMA.S_mo_411930

theorem main :
  ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    (∀ k : ℕ, k ≤ 3 → a^k + (-a)^k + d^k + (-d)^k =
      b^k + (-b)^k + c^k + (-c)^k) ∧
    a^4 + (-a)^4 + d^4 + (-d)^4 ≠ b^4 + (-b)^4 + c^4 + (-c)^4 := by
  sorry

end OMA.S_mo_411930
