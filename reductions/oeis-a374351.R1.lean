import OMAStatements.S_oeis_a374351

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a374351.R1: the primorial-radical triple permutation split into codomain, distinctness and range

A374351 is the greedy sequence with `a(1) = 1`, `a(2) = 2`, where `a(n)` for `n ≥ 3` is the least
unused `k` such that `gcd(k, a(n-2)) = 1` and `rad(a(n-2) * a(n-1) * k)` is a primorial number
(`rad` is the product of the distinct prime factors). The entry conjectures that the sequence is a
permutation of the positive integers, stated as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`; the entry's
separate conjecture about which primes occur is not part of the formalized target.

The three components:

* `H1` (codomain): every term is at least 1. The greedy step is an `sInf` over unused `k` satisfying
  the coprimality and primorial conditions, so this says the conditions are satisfiable at every step
  and 0 is never taken.
* `H2` (distinctness): no positive integer occurs twice; the rule excludes the terms already in the
  history, so again only the junk value could repeat.
* `H3` (range): every positive integer occurs. The primorial condition restricts the radical of a
  product of three consecutive terms, which is a strong arithmetic constraint; nothing known forces
  every integer into the sequence. This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a374351_R1

open OMA.S_oeis_a374351

/-- Every term is at least 1. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) (Set.Ici 1)

/-- No value is used twice. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) (Set.Ici 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a374351.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a374351_R1
