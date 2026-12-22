import Mathlib

/-!
# A124161: a(n) = n*(n-1)*(n^3 + 21*n^2 - 4*n + 96)/120

Source: https://oeis.org/A124161
Credit: @dogaozden

Formulas:
* G.f.: x^2*(3-3*x+3*x^2-2*x^3)/(1-x)^6. - Matthew House, Jan 16 2017
* a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>5.
  - Colin Barker, Jan 16 2017

Formalization notes:
* The NAME of A124161 is this closed form itself (the entry gives no other definition), so
  `a n` is the NAME's closed form, computed in `ℕ` (the product is always divisible by 120,
  which the data `0, 0, 3, 15, 48, ...` reflects; `/` is floor division).
* The g.f. claim is an identity of formal power series over `ℚ`:
  `(∑ a(n) x^n) * (1 - x)^6 = x^2 (3 - 3x + 3x^2 - 2x^3)`.
* The recurrence is stated over `ℤ` for `n > 5`.
-/

namespace OMA.S_oeis_a124161

/-- A124161(n) = n(n-1)(n^3 + 21n^2 - 4n + 96)/120. -/
def a (n : ℕ) : ℕ := n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) / 120

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - X) ^ 6 =
        X ^ 2 * (3 - 3 * X + 3 * X ^ 2 - 2 * X ^ 3) ∧
      ∀ n : ℕ, 5 < n →
        (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
          6 * a (n - 5) - a (n - 6) := by
  sorry

end OMA.S_oeis_a124161
