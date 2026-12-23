import OMAStatements.S_oeis_a294745

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a294745.R1: the triangular-difference permutation split into codomain, distinctness and range

A294745 is the lexicographically first sequence of distinct positive integers whose successive
absolute differences are distinct triangular numbers: `a(1) = 1`, and `a(n)` is the smallest unused
positive integer such that `|a(n) - a(n-1)|` is a triangular number `j(j+1)/2` not already used as a
difference. The entry conjectures that this is a permutation of the positive integers, stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; `a 0 = 0` is a placeholder outside the offset.

The three components:

* `H1` (codomain): every term is at least 1. The admissible set is never empty, because the previous
  term plus a large unused triangular number is admissible, so the `sInf` never returns the junk
  value; everything beyond that is the offset convention.
* `H2` (distinctness): no positive integer occurs twice. The rule asks for an unused term, so a
  repeat again comes only from the junk value.
* `H3` (range): every positive integer occurs. The differences are distinct triangular numbers, so
  the walk can move far and skip over integers; nothing known forces every integer to be visited.
  This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a294745_R1

open OMA.S_oeis_a294745

/-- Every term is at least 1: a candidate always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No positive integer is used twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a294745.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a294745_R1
