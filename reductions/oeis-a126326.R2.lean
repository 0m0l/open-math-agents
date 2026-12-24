import OMAStatements.S_oeis_a126326

-- Reduction oeis-a126326.R2 of A126326: a(1) = 1; for n>1, a(n) = smallest number which is not a sum or product or power of any subset of the numbers a(1) to a(n-1).
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Keep the generating-function identity and split the recurrence by parity of n.

namespace OMA.R_oeis_a126326_R2

open OMA.S_oeis_a126326
open PowerSeries

/-- H1: the generating-function identity. -/
def H1 : Prop :=
  (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) =
    X * (1 - X) * (1 + 3 * X + 6 * X ^ 2 + 11 * X ^ 3 + 10 * X ^ 4 + 15 * X ^ 5 + 6 * X ^ 6 +
      4 * X ^ 7 + 10 * X ^ 8 + 166 * X ^ 10 + 52 * X ^ 11 + 236 * X ^ 12 - 236 * X ^ 13 -
      210 * X ^ 14)

/-- H2: the recurrence for even n > 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → Even n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

/-- H3: the recurrence for odd n > 16. -/
def H3 : Prop :=
  ∀ n : ℕ, 16 < n → Odd n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a126326.main := by
  intro h1 h2 h3
  constructor
  · exact h1
  · intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n hn he
    · exact h3 n hn ho

end OMA.R_oeis_a126326_R2
