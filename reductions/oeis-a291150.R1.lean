import OMAStatements.S_oeis_a291150

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a291150.R1: positivity and the value-one list of A291150, split under the universal quantifier

A291150 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x <= y <= z`,
`2^x + 2^y + 2^z + 1` prime and `2n + 1 = x^2 + y^2 + z^2 + 4 w^2`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the eighteen listed `n`.

The two parts are separate claims: `H2` constrains the counting function, `H1` only its nonvanishing.
-/

namespace OMA.R_oeis_a291150_R1

open OMA.S_oeis_a291150

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 1, 2, 3, 5, 7, 11, 14, 15, 21, 23, 35, 41, 43, 59, 71, 309, 435} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291150.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a291150_R1
