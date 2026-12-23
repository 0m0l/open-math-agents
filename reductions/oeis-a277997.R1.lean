import OMAStatements.S_oeis_a277997

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a277997.R1: the terms-and-differences permutation split into positivity, injectivity and range

A277997 is the lexicographically first sequence of nonprimes with no repeated term whose absolute
first differences are prime and pairwise distinct: `a(1) = 1`, and `a(n+1)` is the least nonprime not
used before such that `|a(n+1) - a(n)|` is a prime not used before as a difference. Angelini and
Falcoz conjecture that the terms together with the differences are a permutation of the positive
integers, stated here for the map `termsAndDiffs` on `ℕ ⊕ ℕ` that sends `inl n` to `a(n+1)` and
`inr n` to `|a(n+2) - a(n+1)|`, with `Set.BijOn termsAndDiffs Set.univ {m | 1 ≤ m}`.

The three components:

* `H1` (codomain): every value is at least 1. Terms are nonprimes `≥ 1` and differences are primes
  `≥ 2`, so the content is that the greedy step never runs out of candidates, i.e. that the `sInf`
  junk value 0 never appears.
* `H2` (injectivity): no value occurs twice. This has three parts: the terms are distinct by the
  "not yet present" clause, the differences are distinct by the "not among the earlier differences"
  clause, and no value occurs both as a term and as a difference. The last is a condition between the
  two families and is not implied by either clause alone.
* `H3` (range): every positive integer occurs, either as a term or as a difference. This is the open
  core: the greedy rule keeps producing small nonprimes and small prime differences, and nothing
  known says that every integer is eventually reached by one of the two families.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a277997_R1

open OMA.S_oeis_a277997

/-- Every term and every difference is at least 1. -/
def H1 : Prop :=
  Set.MapsTo termsAndDiffs Set.univ {m : ℕ | 1 ≤ m}

/-- No value is repeated, including between the terms and the differences. -/
def H2 : Prop :=
  Set.InjOn termsAndDiffs Set.univ

/-- Every positive integer is a term or a difference. The open core. -/
def H3 : Prop :=
  Set.SurjOn termsAndDiffs Set.univ {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a277997.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a277997_R1
