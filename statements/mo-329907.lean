import Mathlib

/-!
Source: https://mathoverflow.net/questions/329907
Credit: @Kay0k1

Product of a genus g curve and the projective line, for pullbacks of degree n effective divisors from the line. Given the Kunneth dimension formula, boundedness on this ray is equivalent to genus zero. No general classification.
-/

namespace OMA.S_mo_329907

theorem main :
  ∀ (g : ℕ) (h : ℕ → ℕ), (∀ n, h n = g*(n+1)) →
    ((∃ B, ∀ n, h n ≤ B) ↔ g = 0) := by
  sorry

end OMA.S_mo_329907
