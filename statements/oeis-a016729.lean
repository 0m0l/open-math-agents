import Mathlib

/-!
# A016729: Highest minimal Hamming distance of any Type 4^H+ Hermitian additive self-dual code over GF(4) of length n.

Source: https://oeis.org/A016729
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 5, 6, 5, 6, ...
The entry records the following conjectures (Chai Wah Wu, Apr 13 2024):
  (F1) a(n) = a(n-1) + a(n-6) - a(n-7) for n > 7.
  (F2) G.f.: x*(-2*x^6 + x^5 + x^4 + x + 1)/(x^7 - x^6 - x + 1).

Reading: the sequence is taken to be the one given by the terms a(1), ..., a(7) of the
DATA section and the conjectured recurrence (F1) for n >= 8 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 22 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a016729

open PowerSeries

/-- A016729: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 8`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 3
  | n + 8 => a (n + 7) + a (n + 2) - a (n + 1)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * (X ^ 7 - X ^ 6 - X + 1) = (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a016729
