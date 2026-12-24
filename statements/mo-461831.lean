import Mathlib

/-!
Source: https://mathoverflow.net/questions/461831
Credit: @Kay0k1

Weight zero on a connected integral base in the constant simplex model: the alternating face complex of integer cycles has zero positive homology and degree zero group Z. This computes the cycle side only; no comparison of motivic constructions is assumed or proved.
-/

namespace OMA.S_mo_461831

-- Alternating sum of n+1 identity faces in positive degree.
def boundary (n : ℕ) (x : ℤ) : ℤ := if n % 2 = 0 then x else 0

theorem main :
  (∀ n : ℕ, ∀ x : ℤ, boundary (n+1) x = 0 ↔ ∃ y, boundary (n+2) y = x) ∧
    (∀ x : ℤ, boundary 1 x = 0) := by
  sorry

end OMA.S_mo_461831
