import OMAStatements.S_oeis_a367949

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a367949.R1: the sopf-square walk split into codomain, distinctness and range

A367949 is the lexicographically earliest sequence of distinct positive integers starting at 1
such that the sum of the distinct prime factors (sopf) of the sum of two consecutive terms is a
perfect square.

* `H1` (codomain): every term is a positive integer.
* `H2` (distinctness): no term repeats (greedy rule).
* `H3` (range): every positive integer occurs.

`H1` also covers the `sopf` convention: `sopf 1 = 0` is a square, which is why the greedy step
always has a candidate at `k = 1`.
-/

namespace OMA.R_oeis_a367949_R1

open OMA.S_oeis_a367949

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a367949.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a367949_R1
