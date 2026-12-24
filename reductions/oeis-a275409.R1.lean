import OMAStatements.S_oeis_a275409

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275409.R1: positivity away from 3 and 10, and the value-one list of A275409

A275409 counts the quadruples `(w, x, y, z)` of nonnegative integers with `w + x + 2 y + 4 z`
a square and `n = 2 w^2 + x^2 + y^2 + z^2`.  The entry states:

* `H1`: the count is positive for every `n` other than `3` and `10`.
* `H2`: the count is `1` only for the 23 listed `n`.

The two excluded values are part of the stated claim, not a weakening introduced here.
-/

namespace OMA.R_oeis_a275409_R1

open OMA.S_oeis_a275409

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, (n ≠ 10 → n ≠ 3 → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 2, 7, 8, 9, 12, 14, 15, 22, 23, 24, 25, 36, 39, 44, 45, 60, 87, 98, 106, 110, 111,
     183} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275409.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a275409_R1
