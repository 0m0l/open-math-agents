import OMAStatements.S_oeis_a336893

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a336893.R1: the lexicographically-least coprime sequence split into codomain, distinctness and range

A336893: the lexicographically least sequence of distinct positive integers such that for every `n`
the digit sum of the first `n` terms is coprime to their concatenation. The claim, stated as
`Set.BijOn a (Set.Ici 1) (Set.Ici 1)`, is that this sequence is a permutation of the positive
integers. Hasler's comment in the entry shows that a next term always exists, so the greedy
definition is total; `a 0` is a junk value and is not constrained.

The three pieces of `Set.BijOn`:

* `H1` (codomain): every term is at least 1. The value `a 0` is junk, so this is the statement that
  the offset is respected and no `sInf` junk value leaks into a term.
* `H2` (distinctness): the condition is applied to distinct integers, so a repeat can only come from
  the junk value.
* `H3` (range): every positive integer occurs. Coprimality of a digit sum with a concatenation is a
  condition on decimal digits, and nothing known forces every integer past it; this is the open
  core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a336893_R1

open OMA.S_oeis_a336893

/-- Every term is at least 1: the offset half of the permutation claim. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No integer is taken twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a336893.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a336893_R1
