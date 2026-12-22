import OMAStatements.S_oeis_a055176

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a055176.R1: the permutation claim split into codomain, distinctness and range

A055176 is the list of distinct terms of the segment sequence A055174/A055190 (each segment lists
every integer written so far, in order of first occurrence, each followed by the number of times it
has been written before), in order of first occurrence; the conjecture is that it is a permutation
of the positive integers, stated as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.

`Set.BijOn` is the conjunction of three claims, and they are three different pieces of work:

* `H1` (codomain): every term is a positive integer. Entries of a stage are positive integers by
  construction, so this is the statement that the `sInf`/`getD` junk value never becomes a value,
  i.e. that a stage with at least `n` distinct terms always exists.
* `H2` (distinctness): two different positive indices never give the same integer. A
  first-occurrence list has distinct entries, and stages are prefixes of each other, so this is
  bookkeeping about the stage chosen by `a`.
* `H3` (range): every positive integer occurs. The statement file records that this is exactly
  where the content lies; the growth of the counters is what would produce new integers, and
  nothing so far bounds what the segments produce.

No hypothesis mentions the target, another hypothesis or `main`; `main` only repacks the three
components of the definition.
-/

namespace OMA.R_oeis_a055176_R1

open OMA.S_oeis_a055176

/-- Every term is at least 1: `a` lands in the positive integers. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- Two positive indices with the same value are equal: no integer is listed twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs as a term. This is the open core of the conjecture. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055176.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a055176_R1
