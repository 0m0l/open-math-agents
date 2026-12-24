import Mathlib

/-!
Source: https://mathoverflow.net/questions/462423
Credit: @Kay0k1

Diagonal Hodge page criterion for BG. If first-page groups off the diagonal vanish, every higher differential of bidegree (r,1-r) vanishes given pagewise subquotient propagation. Does not construct a complex or projective model.
-/

namespace OMA.S_mo_462423

theorem main :
  ∀ (E : ℕ → ℤ → ℤ → Type) [∀ r p q, AddCommGroup (E r p q)],
    (∀ p q, p ≠ q → ∀ x : E 1 p q, x = 0) →
    (∀ r p q, (∀ x : E r p q, x = 0) → ∀ x : E (r+1) p q, x = 0) →
    ∀ (r : ℕ), 1 ≤ r → ∀ (p q : ℤ) (d : E r p q →+ E r (p+r) (q+1-r)), d = 0 := by
  sorry

end OMA.S_mo_462423
