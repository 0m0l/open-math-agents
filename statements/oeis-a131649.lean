import Mathlib

/-!
# A131649: Number of distinct improper 2-coloring of edges for odd-order cyclic graphs.

Source: https://oeis.org/A131649
Credit: @vivanpoddar

The sequence (offset 3) begins 4, 8, 16, 32, 54, 82, 116, 156, 202, 254, 312, 376, 446, 522, ...
The entry records two conjectures:
  (F1) Conjectured g.f.: 4 + (2*x*((x-2)^2*x-4))/(x-1)^3. (Harvey P. Dale, Jul 07 2013)
  (F2) For n>4, a(n) = 3*n^2 - 17*n + 26 (conjectured). (Ralf Stephan, Jul 08 2013)

Reading: the sequence is taken to be the one given by (F2) for n > 4 together with the two initial
terms a(3) = 4, a(4) = 8 of the DATA section, and the theorem states that the conjectured
generating function (F1) is the generating function of this sequence. As usual for such entries,
the series in (F1) starts at the offset: its coefficient of x^k is a(k + 3). The identity is stated
after multiplying by the denominator (x-1)^3.

Numerical check (Python): (F2) with the two initial terms reproduces all 32 terms of the DATA
section, and the expansion of (F1) agrees with it for the first 300 coefficients.
-/

namespace OMA.S_oeis_a131649

open PowerSeries

/-- A131649 (offset 3): `a(3) = 4`, `a(4) = 8` and `a(n) = 3 n^2 - 17 n + 26` otherwise
(formula (F2), used for `n > 4`). -/
def a (n : ℕ) : ℤ :=
  if n = 3 then 4 else if n = 4 then 8 else 3 * (n : ℤ) ^ 2 - 17 * n + 26

/-- The conjectured generating function (F1): `sum_k a(k+3) x^k = 4 + 2x((x-2)^2 x - 4)/(x-1)^3`,
after multiplying by `(x-1)^3`. -/
theorem main :
    PowerSeries.mk (fun k => a (k + 3)) * (X - 1) ^ 3 =
      (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a131649
