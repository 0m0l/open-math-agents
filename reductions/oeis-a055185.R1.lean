import OMAStatements.S_oeis_a055185

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a055185.R1: the seed-5 segment permutation split into codomain, distinctness and range

A055185 repeats the A055179 construction with first term 5: each segment lists every integer written
so far in order of first occurrence, each followed by the count of its earlier occurrences, `stage n`
is the first term followed by the first `n` segments, and `a n` is the `n`-th distinct number to
appear (the entry's data are the first occurrences in A055183, the sequence with first term 5). The
entry conjectures that `a` is a permutation of the positive integers, stated as
`Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

The three pieces:

* `H1` (codomain): every term is at least 1. The stage `sInf {k | n - 1 < (stage k).eraseDups.length}`
  exists because the number of times 5 has been written grows with every segment and 5 is written
  each time; beyond that the codomain half is bookkeeping.
* `H2` (distinctness): a first-occurrence list has distinct entries and the stages are prefixes of one
  another, so equal terms force equal indices.
* `H3` (range): every positive integer occurs. The counters are the only source of new integers and
  nothing bounds which ones they produce; this is the open core, equivalent to the conjecture
  recorded in A055183.

`main` repacks the definition of `Set.BijOn`.
-/

namespace OMA.R_oeis_a055185_R1

open OMA.S_oeis_a055185

/-- Every term is at least 1. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- Distinct indices give distinct integers. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055185.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a055185_R1
