import Mathlib

/-!
Source: https://mathoverflow.net/questions/336394
Credit: @Kay0k1

Split K0 obstruction for product coefficients: in the two rank coordinates of a product of fields, diagonal Tate generators cannot generate the first idempotent summand, even by fractions with nonzero denominator. This tests additivity, not a computation of DM.
-/

namespace OMA.S_mo_336394

theorem main :
  ∀ (L : ℤ) (p q : Polynomial ℤ), q.eval L ≠ 0 →
    ((1,0) : ℤ × ℤ) + (0,1) = (1,1) ∧
    ((1,0) : ℤ × ℤ) * (q.eval L,q.eval L) ≠ (p.eval L,p.eval L) := by
  sorry

end OMA.S_mo_336394
