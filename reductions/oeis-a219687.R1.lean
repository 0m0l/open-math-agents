import OMAStatements.S_oeis_a219687

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a219687.R1: the numerator identity and the order-10 recurrence of A219687

The entry states the ordinary generating function of the minimum counts of the sorted ternary array
through its numerator after multiplying by `(1-x)^10`, and conjectures the order-10 recurrence that
the numerator produces:

* `H1`: the numerator coefficients are the alternating binomial combination of the lagged values.
* `H2`: `a` satisfies the order-10 recurrence from `n > 15`.

These are the two conjuncts of `main`.  `H1` is a statement about the coefficient sequence, `H2`
the recurrence of the terms.
-/

namespace OMA.R_oeis_a219687_R1

open OMA.S_oeis_a219687

/-- Step H1: the numerator as an alternating binomial combination -/
def H1 : Prop :=
  (∀ n : ℕ, lag n 0 - 10*lag n 1 + 45*lag n 2 - 120*lag n 3 + 210*lag n 4 - 252*lag n 5 + 210*lag n 6 - 120*lag n 7 + 45*lag n 8 - 10*lag n 9 + lag n 10 = numerator n)

/-- Step H2: the order-10 recurrence from n > 15 -/
def H2 : Prop :=
  (∀ n : ℕ, 15 < n → a n = 10*a (n-1) - 45*a (n-2) + 120*a (n-3) - 210*a (n-4) + 252*a (n-5) - 210*a (n-6) + 120*a (n-7) - 45*a (n-8) + 10*a (n-9) - a (n-10))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219687.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219687_R1
