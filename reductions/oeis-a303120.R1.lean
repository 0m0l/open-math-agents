import OMAStatements.S_oeis_a303120

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a303120.R1: Barker's closed form and its order-12 recurrence

A303120 sums the areas of the rectangles `p x q` with `p + q = n^2`.  Colin Barker's conjectures
are the two conjuncts of `main`:

* `H1`: the closed form `a(n) = n^2 (-4 + 3 (1 + (-1)^n) n^2 + 4 n^4) / 48` over the rationals.
* `H2`: the order-12 linear recurrence with constant coefficients, from `n > 12`.

`H1` is the explicit value, `H2` the recurrence it satisfies.
-/

namespace OMA.R_oeis_a303120_R1

open OMA.S_oeis_a303120

/-- Step H1: Barker's closed form over the rationals -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (n : ℚ) ^ 2 * (-4 + 3 * (1 + (-1) ^ n) * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 4) / 48)

/-- Step H2: the order-12 recurrence from n > 12 -/
def H2 : Prop :=
  (∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * a (n - 1) + 4 * a (n - 2) - 10 * a (n - 3) - 5 * a (n - 4) + 20 * a (n - 5) - 20 * a (n - 7) + 5 * a (n - 8) + 10 * a (n - 9) - 4 * a (n - 10) - 2 * a (n - 11) + a (n - 12))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303120.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a303120_R1
