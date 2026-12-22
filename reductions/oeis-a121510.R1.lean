import OMAStatements.S_oeis_a121510

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a121510.R1: the Collatz cycle lengths split into exhaustiveness and the five cycles

A121510 is the conjectured complete list of cycle lengths of the `3x+1` map on the integers,
`1, 2, 3, 5, 18`, stated as
`{k | ∃ x ∈ Function.periodicPts collatz, Function.minimalPeriod collatz x = k} = {1, 2, 3, 5, 18}`.

The two inclusions are different problems:

* `H1` (exhaustiveness): every cycle length is one of `1, 2, 3, 5, 18`. This ranges over all
  periodic points of the map on `ℤ` and is the open half: it is the generalized cycle conjecture,
  and it says nothing about the five cycles the entry exhibits.
* `H2` (the five lengths): `1, 2, 3, 5, 18` really occur. The witnesses are explicit: the fixed
  point `0` (length 1), `-1 ↦ -2 ↦ -1` (length 2), `4 ↦ 2 ↦ 1 ↦ 4` (length 3), the cycle
  `-5, -14, -7, -20, -10` (length 5) and the cycle starting at `-17` (length 18). Each is checked by
  computing `minimalPeriod` on the displayed orbit.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a121510_R1

open OMA.S_oeis_a121510

/-- Every occurring cycle length is in the list: the generalized cycle conjecture. -/
def H1 : Prop :=
  {k : ℕ | ∃ x ∈ Function.periodicPts collatz, Function.minimalPeriod collatz x = k} ⊆ {1, 2, 3, 5, 18}

/-- The five listed lengths occur, exhibited by explicit cycles. -/
def H2 : Prop :=
  {1, 2, 3, 5, 18} ⊆ {k : ℕ | ∃ x ∈ Function.periodicPts collatz, Function.minimalPeriod collatz x = k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121510.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a121510_R1
