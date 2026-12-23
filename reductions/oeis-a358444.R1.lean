import OMAStatements.S_oeis_a358444

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a358444.R1: the gcd-with-squares permutation split into codomain, distinctness and range

A358444 sets `a(1) = 1`, `a(2) = 2`, and for `n > 2` takes `a(n)` to be the smallest positive integer
not yet used that shares a common factor greater than 1 with `a(n-2)^2 + a(n-1)^2`. The entry
conjectures that `a` is a permutation of the positive integers, stated as
`Set.BijOn a (Set.Ici 1) (Set.Ici 1)`; `a 0` is a junk value and is not constrained.

The three components:

* `H1` (codomain): every term is at least 1. The greedy step is an `sInf` over unused `m` with
  `1 < gcd m (y^2 + x^2)`, so this is the statement that such an `m` always exists and the junk value
  0 never becomes a term; a suitable multiple of any prime factor of `y^2 + x^2` is admissible.
* `H2` (distinctness): two positive indices never carry the same value. The search excludes the list
  so far, so a repeat again comes only from the junk value.
* `H3` (range): every positive integer occurs. The gcd condition only ever asks for a shared factor
  with a sum of two squares, and nothing known forces every integer to satisfy it at some step; this
  is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a358444_R1

open OMA.S_oeis_a358444

/-- Every term is at least 1. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value is used twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358444.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a358444_R1
