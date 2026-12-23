import OMAStatements.S_oeis_a367950

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a367950.R1: the sopf-cube walk split into codomain, distinctness and range

A367950 is the lexicographically earliest sequence of distinct positive integers starting at 1
such that the sum of the distinct prime factors of the sum of two consecutive terms is a perfect
cube.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs.

It is the perfect-cube companion of A367949 in this batch; the step condition differs, the split
does not.
-/

namespace OMA.R_oeis_a367950_R1

open OMA.S_oeis_a367950

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a367950.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a367950_R1
