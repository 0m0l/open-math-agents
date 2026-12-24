import OMAStatements.S_oeis_a303428

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a303428.R1: two representations by x(3x-2) and powers of 3: positivity and the second normal form

A303428 counts the representations `n = x(3x-2) + y(3y-2) + 3^u + 3^v` with `x ≤ y` and `u ≤ v`.
The entry states two conjectures (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: the count is positive for every `n > 1`.
* `H2`: every `n > 1` also has a representation `x(3x+2) + y(3y+2) + 3^z + 3^w` with `y, z, w`
  nonnegative and `x` an integer (no ordering constraint on the polynomial part).

`H2` is about a different polynomial family (`3x+2` instead of `3x-2`), so it is not a restatement of
`H1`; both are existence statements about `n`.
-/

namespace OMA.R_oeis_a303428_R1

open OMA.S_oeis_a303428

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ (x : ℤ) (y z w : ℕ),
        x * (3 * x + 2) + (y : ℤ) * (3 * (y : ℤ) + 2) + 3 ^ z + 3 ^ w = (n : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303428.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a303428_R1
