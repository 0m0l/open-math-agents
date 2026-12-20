import OMAStatements.S_oeis_a057702

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a057702.R1: the complete list of even non-sums of two twin lucky numbers split into its two inclusions

A057702 lists the even numbers that are not the sum of two twin lucky numbers, where a twin
lucky number (A057701) is a lucky number `m` such that `m + 2` or `m - 2` is lucky, and the two
summands need not be distinct. The entry records the conjecture that its data are complete: the
63 numbers from 92 to 7038 are all of them. The statement sets `IsA057702 n` to be
`0 < n ∧ Even n ∧ ¬ IsSumOfTwoTwinLucky n` and lists the 63 values as `a057702Terms`.

The equality of sets is two independent claims:

* `H1` (nothing missing): every positive even `n` that is not a sum of two twin lucky numbers
  belongs to the list. This quantifies over all `n`: beyond 7038 the pair sums must cover every
  even number, and none of the values between the listed ones may have been overlooked. This is
  the open half; any proof has to control which even numbers the sums of twin lucky numbers
  reach.
* `H2` (the 63 witnesses): each listed value is positive, even, and is not a sum of two twin
  lucky numbers. This is finite: the lucky sieve up to 7038 decides it, and it also fixes the
  reading of a sum, which allows `p = q`.

`main` is `Set.Subset.antisymm`, since the target is an equality of sets.
-/

namespace OMA.R_oeis_a057702_R1

open OMA.S_oeis_a057702

/-- Every even number outside the list is a sum of two twin lucky numbers: the exhaustive half. -/
def H1 : Prop :=
  {n : ℕ | IsA057702 n} ⊆ a057702Terms

/-- Each of the 63 listed numbers really is an even non-sum: the finite half. -/
def H2 : Prop :=
  a057702Terms ⊆ {n : ℕ | IsA057702 n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057702.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a057702_R1
