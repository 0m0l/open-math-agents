import OMAStatements.S_oeis_a253279

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a253279.R1: the spiral permutation split into positive values, distinctness and range

A253279 fills a clockwise square spiral: 1 at the origin, 2 to its east, 3 south of 2, and so on;
the values at positions 1, 2, 4, 6, 8 are preset to 1, 2, 3, 4, 5, and every other value is the least
unused positive integer that shares a factor (gcd > 1) with each already-filled lattice neighbour.
The entry (Shevelev) conjectures that the sequence is a permutation of the positive integers, stated
as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

The three components:

* `H1` (codomain): every term is at least 1. The greedy step takes an `sInf` over admissible integers,
  so this is the statement that the admissible set is never empty and the junk value 0 never appears;
  a filled prefix always has neighbours, and the rule is designed so that a candidate exists.
* `H2` (distinctness): two positive indices never carry the same value. The rule excludes the values
  already in the prefix, and separately excludes the presets 3, 4, 5 from the search; distinctness
  therefore has to account for the presets and for the junk value, not only for the `m ∉ L` clause.
* `H3` (range): every positive integer occurs somewhere in the spiral. The walk visits new lattice
  points forever, but a value is admitted only through a gcd condition with its neighbours, and
  nothing known forces every integer past it. This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a253279_R1

open OMA.S_oeis_a253279

/-- Every term is at least 1: the greedy search never returns the junk value 0. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value is placed twice in the spiral. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a253279.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a253279_R1
