import OMAStatements.S_oeis_a055179

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a055179.R1: the first-occurrence permutation split into codomain, distinctness and range

A055179 is the list of distinct terms of the segment sequence A055177, in order of first occurrence:
the segments start from 3, and each new segment lists every integer written so far, in order of first
occurrence, each followed by the number of times it has already been written before that segment;
`stage n` is the first term followed by the first `n` segments, and `a n` is the entry at zero-based
position `n - 1` of the distinct terms of a stage long enough to contain it. The entry conjectures
that this sequence is a permutation of the positive integers, stated as
`Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

`Set.BijOn` is the conjunction of three claims, and they are three different pieces of work:

* `H1` (codomain): every term is a positive integer. Entries of a stage are positive by construction,
  so the content is that a stage with at least `n` distinct terms exists at all, i.e. that the `sInf`
  in the definition of `a` never falls back on 0. The statement file records why it does not: the
  number of times 3 has been written grows with every segment and 3 is written each time, so the
  prefixes contain unboundedly many distinct terms.
* `H2` (distinctness): two different positive indices never give the same integer. A first-occurrence
  list has distinct entries and each stage is a prefix of the next, so this is bookkeeping about the
  stage that `a` reads.
* `H3` (range): every positive integer occurs. The statement file notes that, the terms being positive
  and distinct, this is equivalent to the conjecture recorded in A055177, and that the segments
  produce new integers only through the counters: nothing known bounds which integers they reach.
  This is the open core.

No hypothesis mentions the target, another hypothesis or `main`; `main` only repacks the three
components of `Set.BijOn`.
-/

namespace OMA.R_oeis_a055179_R1

open OMA.S_oeis_a055179

/-- Every term is at least 1: `a` lands in the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- Two positive indices with the same value are equal: no integer is listed twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs as a term. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055179.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a055179_R1
