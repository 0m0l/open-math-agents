import OMAStatements.S_oeis_a157182

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a157182.R1: the permutation claim split into injectivity and full range

A157182 is the square array read by antidiagonals, filled greedily with positive integers, each used
at most once, so that horizontally and vertically adjacent entries sum to a prime. Hasler (2009)
asks whether this is a permutation of the positive integers; we state `Function.Injective a` and
`Set.range a = {m | 0 < m}`.

The two halves:

* `H1` (injectivity): no entry is reused. Each new entry is the least positive integer not yet used
  whose sums with its already filled neighbours are prime; injectivity is the statement that this
  least choice never repeats a value.
* `H2` (full range): every positive integer eventually appears somewhere in the array. Since each
  cell only sees its two earlier neighbours, the constraint is local, and nothing known forces every
  integer into the grid; this is the open half.

`main` pairs the two `∧`-components of the target.
-/

namespace OMA.R_oeis_a157182_R1

open OMA.S_oeis_a157182

/-- No entry of the array is used twice: injectivity. -/
def H1 : Prop :=
  Function.Injective a

/-- Every positive integer occurs in the array: full range. -/
def H2 : Prop :=
  Set.range a = {m : ℕ | 0 < m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157182.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a157182_R1
