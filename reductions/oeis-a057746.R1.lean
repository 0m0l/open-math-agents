import OMAStatements.S_oeis_a057746

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a057746.R1: the list of even non-sums split into exhaustiveness and the nine witnesses

A057746 lists the even numbers that are not the sum of a pair of twin even-lucky numbers (A045955,
A045956), with data `2, 292, 324, 356, 372, 612, 1074, 1202, 1842`; the entry conjectures that the
list is complete, i.e. `{n | 0 < n ∧ Even n ∧ ¬ IsTwinEvenLuckySum n}` equals this finite set.

The equality of sets is two independent claims:

* `H1` (no others): every positive even number that is not such a sum is one of the nine. This is
  the exhaustive half: it quantifies over all even numbers and is where any argument about the
  density of sums of twin even-lucky numbers would have to live.
* `H2` (the nine witnesses): each of the nine numbers is positive, even, and is **not** the sum of
  two twin even-lucky numbers. This is a finite verification: one has to know the even-lucky numbers
  and their twins far enough to rule out all pairwise sums.

`main` is `Set.Subset.antisymm`, since the target is an equality of sets.
-/

namespace OMA.R_oeis_a057746_R1

open OMA.S_oeis_a057746

/-- No exception is missing from the list: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | 0 < n ∧ Even n ∧ ¬ IsTwinEvenLuckySum n} ⊆ ({2, 292, 324, 356, 372, 612, 1074, 1202, 1842} : Set ℕ)

/-- Each of the nine listed even numbers really is not such a sum: the finite verification. -/
def H2 : Prop :=
  ({2, 292, 324, 356, 372, 612, 1074, 1202, 1842} : Set ℕ) ⊆ {n : ℕ | 0 < n ∧ Even n ∧ ¬ IsTwinEvenLuckySum n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057746.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a057746_R1
