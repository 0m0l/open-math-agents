import OMAStatements.S_oeis_a266118

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a266118.R1: the factorial-base permutation split into positivity, distinctness and range

A266118 is the index sequence of A266117: A266117 is the lexicographically first injection of the
positive integers with `a(1) = 1` such that the factorial-base representation of `a(n) * a(n+1)` has
no nonzero digit twice (A265349), and A266118 asks at which position each `n` occurs. The entry
conjectures that A266117 is not only injective but surjective as well, i.e. a permutation of the
positive integers; that is stated here as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}` for A266117's own
term function, whose prefix is built newest-first in `terms`.

The three components:

* `H1` (codomain): every term is at least 1. `next` is an `sInf` over unused positive `k` with a
  factorial-base condition on `a(n) * k`, so this says the condition is satisfiable at every step and
  the junk value 0 never becomes a term.
* `H2` (distinctness): no positive integer occurs twice. The search excludes the earlier terms, so a
  repeat could only come from the junk value; the factorial-base condition itself is not what makes
  the sequence injective.
* `H3` (range): every positive integer occurs — the entry's conjecture that A266117 is surjective.
  The condition is on factorial-base digits of a product, and nothing known forces every integer past
  it. This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a266118_R1

open OMA.S_oeis_a266118

/-- Every term is at least 1: the greedy step always finds a candidate. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No positive integer is used twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs: A266117 is surjective. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266118.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a266118_R1
