import OMAStatements.S_oeis_a275824

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275824.R1: positivity and the value-one list of A275824, split under the universal quantifier

A275824 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x <= y <= z` and
`n = pen(x) + pen(y) + pen(z) + 2 pen(w)`, where `pen(k) = k(3k-1)/2` is the pentagonal number.
The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the twelve listed `n`.
-/

namespace OMA.R_oeis_a275824_R1

open OMA.S_oeis_a275824

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 1, 4, 6, 8, 9, 18, 19, 21, 33, 40, 43} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275824.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a275824_R1
