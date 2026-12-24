import OMAStatements.S_oeis_a306239

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a306239.R1: positivity with the value-one list, and the x^6 claim of A306239

A306239 counts the quadruples `(x, y, z, w)` with `x <= y`, `z <= w` and
`n = x^3 + y^3 + pen(z) + pen(w)`, where `pen(k) = k(3k-1)/2`.  The entry states two claims, and
`main` is their conjunction:

* `H1`: for every `n` the count is positive and equals `1` only for `n = 0, 4, 5, 16, 20, 46`.
* `H2`: every `n != 16` is `x^6 + y^3 + pen(z) + pen(w)`.

`H2` is the entry's separate claim with a sixth power in place of one cube.
-/

namespace OMA.R_oeis_a306239_R1

open OMA.S_oeis_a306239

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n ∧ (a n = 1 →
        n ∈ ({0, 4, 5, 16, 20, 46} : Finset ℕ)))

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, n ≠ 16 → ∃ x y z w : ℕ, x ^ 6 + y ^ 3 + pen z + pen w = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306239.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a306239_R1
