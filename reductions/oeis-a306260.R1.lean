import OMAStatements.S_oeis_a306260

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a306260.R1: positivity and the value-one list of A306260, split under the universal quantifier

A306260 counts the quadruples `(w, x, y, z)` of nonnegative integers with
`n = w(4w+1) + x(4x-1) + y(4y-2) + z(4z-3)`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the twelve listed `n`.
-/

namespace OMA.R_oeis_a306260_R1

open OMA.S_oeis_a306260

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 1, 2, 4, 7, 9, 11, 14, 23, 25, 28, 37} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306260.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a306260_R1
