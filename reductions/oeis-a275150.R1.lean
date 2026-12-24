import OMAStatements.S_oeis_a275150

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275150.R1: positivity and the value-one list of A275150, split under the universal quantifier

A275150 counts the tuples `(x, y, z, k)` of nonnegative integers with `k` in `{1, 5}`,
`z = 0` only when `k = 1`, and `n = x^3 + 2 y^2 + k z^2`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the ten listed `n`.

The restriction `k` in `{1, 5}` and the special case `z = 0` are part of the stated definition, not
of the split.
-/

namespace OMA.R_oeis_a275150_R1

open OMA.S_oeis_a275150

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 15, 79, 120, 218, 399, 454, 622, 725, 3240} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275150.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a275150_R1
