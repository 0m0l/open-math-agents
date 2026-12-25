import Mathlib

/-!
Source: https://mathoverflow.net/questions/411984
Credit: @Kay0k1

Regular convex subsearch: classify all polygon size and valence pairs satisfying the strict vertex angle test in dimension three. Applying the test to both facets and vertex figures still admits the spurious 4D candidate (5,3,5). No exhaustive uniform search or realization claim.
-/

namespace OMA.S_mo_411984

theorem main :
  (∀ p q : ℕ, 3 ≤ p → 3 ≤ q →
    (p*q < 2*(p+q) ↔ (p = 3 ∧ q ≤ 5) ∨ (q = 3 ∧ p ≤ 5) )) ∧
    (5*3 < 2*(5+3) ∧ 3*5 < 2*(3+5) ∧ (5:ℕ)*5 ≥ 2*(5+5)) := by
  sorry

end OMA.S_mo_411984
