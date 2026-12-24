import OMAStatements.S_oeis_a275604

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275604.R1: the distinct-link concatenation permutation split into codomain, distinctness and range

A275604 is the variant of A275603 that additionally requires all concatenations
`concat (a n) |a n - a (n+1)|` to be different from one another, each term being the smallest
unused integer that keeps both properties (Angelini and Falcoz; the two sequences share their
first 174 terms). The entry conjectures that A275604 is a permutation of the positive integers.

The three components:

* `H1` (codomain): every term is positive — the `sInf` defining each term is attained, so the
  rule never gets stuck. The extra link condition removes only finitely many candidates at each
  step, and this hypothesis records that candidates remain.
* `H2` (distinctness): terms never repeat, since `m ∉ l` is required.
* `H3` (range): every positive integer occurs. This is the open core. Both conditions restrict
  the next term: it must make a prime concatenation with the previous term and a link value
  that has not been seen, and no argument is known that every integer survives them.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a275604_R1

open OMA.S_oeis_a275604

/-- Every term is positive: a candidate satisfying both conditions always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}

/-- No value repeats among the terms. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275604.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a275604_R1
