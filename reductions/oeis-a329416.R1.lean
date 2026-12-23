import OMAStatements.S_oeis_a329416

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a329416.R1: the prime-pair-sum permutation split into codomain, distinctness and range

A329416 is the lexicographically earliest sequence of distinct positive integers such that among the
pairwise sums of any ten consecutive terms there are exactly two prime sums. The first nine terms are
1, 2, 3, 7, 13, 19, 23, 25, 31 and from the tenth on each term is the least unused `k` for which the
ten numbers formed by `k` and the nine preceding terms have exactly two prime pairwise sums. Hasler
conjectures that this is a permutation of the positive integers, stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

The three components:

* `H1` (codomain): every term is at least 1. The term is an `sInf` over admissible `k`, so this is
  the statement that the set of admissible values is never empty; if it were, `sInf` would produce
  the junk value 0 and the codomain claim would fail.
* `H2` (distinctness): no positive integer occurs twice. The rule explicitly excludes the terms
  already used (`k ∉ l`), so a repeat could only come from the junk value.
* `H3` (range): every positive integer occurs. The condition is on the number of prime sums in a
  sliding window of ten terms, and nothing known forces every integer to be admissible eventually;
  the entry's data (`a(10^6) = 10^6 + 2`) are evidence but not a proof. This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a329416_R1

open OMA.S_oeis_a329416

/-- Every term is at least 1: an admissible value always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}

/-- No positive integer is used twice. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329416.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a329416_R1
