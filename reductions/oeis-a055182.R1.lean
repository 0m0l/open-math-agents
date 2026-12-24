import OMAStatements.S_oeis_a055182

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a055182.R1: the seed-4 segment permutation split into codomain, distinctness and range

A055182 is the same construction as A055179 with the first term 4 instead of 3: the segments are
generated as at A055168 starting from 4, each new segment listing every integer written so far in
order of first occurrence, each followed by the number of times it has been written before that
segment; `a n` is the `n`-th distinct number to appear (the entry's data are the first occurrences in
A055180, the sequence with first term 4). The conjecture is that `a` is a permutation of the positive
integers, stated as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

The three components of the definition:

* `H1` (codomain): every term is at least 1. As in A055179 the entries are positive by construction,
  so this is the statement that the stage chosen by `sInf` exists: the count of 4 grows with every
  segment and 4 is written each time, so the stages have unboundedly many distinct terms.
* `H2` (distinctness): different positive indices give different integers, because the entries of a
  first-occurrence list are distinct and the stages are nested prefixes.
* `H3` (range): every positive integer occurs. This is the open core, equivalent (terms being
  positive and distinct) to the conjecture recorded in A055180 that every positive integer appears.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a055182_R1

open OMA.S_oeis_a055182

/-- Every term is at least 1. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No positive integer is listed twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055182.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a055182_R1
