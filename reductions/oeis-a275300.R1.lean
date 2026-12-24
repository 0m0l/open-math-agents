import OMAStatements.S_oeis_a275300

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275300.R1: positivity and the value-one list of A275300, split under the universal quantifier

A275300 counts the tuples `(x, y, z, w)` with `x, y, z` integers, `w` nonnegative,
`|y| <= x`, `|y| <= |z|`, `x + y + z` a square and `n = x^2 + y^2 + z^2 + w^3`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the eleven listed `n`.
-/

namespace OMA.R_oeis_a275300_R1

open OMA.S_oeis_a275300

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 5, 12, 20, 23, 31, 47, 71, 103, 148, 164} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275300.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a275300_R1
