import OMAStatements.S_oeis_a129833

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a129833.R1: Mathar's two recurrences for A129833

A129833 is `Sum_{k=0..n} C(n+1, k+1) * C(n, k) * k!`.  R. J. Mathar's comments conjecture two
linear recurrences with polynomial coefficients, the two conjuncts of `main`:

* `H1`: the order-5 recurrence, from `n >= 5`.
* `H2`: the order-3 recurrence, from `n >= 3`.

The ranges start where every term of the recurrence is defined.  Each recurrence determines the
sequence together with its initial terms; neither follows from the other.
-/

namespace OMA.R_oeis_a129833_R1

open OMA.S_oeis_a129833

/-- Step H1: the order-5 recurrence from n >= 5 -/
def H1 : Prop :=
  (∀ n : ℕ, 5 ≤ n → (n + 1 : ℤ) * a n - (n : ℤ) * (2 * n + 5 : ℤ) * a (n - 1) + (n - 1 : ℤ) * ((n : ℤ) ^ 2 + 6 * n + 3) * a (n - 2) - (n - 2 : ℤ) * (3 * (n : ℤ) ^ 2 - 2) * a (n - 3) + (n - 2 : ℤ) * ((n : ℤ) - 3) * (3 * n - 4 : ℤ) * a (n - 4) - ((n : ℤ) - 4) * ((n : ℤ) - 3) ^ 2 * a (n - 5) = 0)

/-- Step H2: the order-3 recurrence from n >= 3 -/
def H2 : Prop :=
  (∀ n : ℕ, 3 ≤ n → (n + 1 : ℤ) * ((n : ℤ) ^ 2 - 4 * n + 2) * a n - (n : ℤ) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 6 * n + 3) * a (n - 1) + (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 - 2 * (n : ℤ) ^ 2 - 2 * n - 2) * a (n - 2) - ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 2 * n - 1) * ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129833.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a129833_R1
