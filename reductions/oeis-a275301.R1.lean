import OMAStatements.S_oeis_a275301

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275301.R1: positivity and the value-one list of A275301, split under the universal quantifier

A275301 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x + 2 y` a cube and
`n = x^2 + y^2 + z^2 + 2 w^2`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the eighteen listed `n`.
-/

namespace OMA.R_oeis_a275301_R1

open OMA.S_oeis_a275301

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 5, 6, 7, 8, 11, 14, 15, 30, 78, 90, 93, 106, 111, 117, 125, 223, 335} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275301.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a275301_R1
