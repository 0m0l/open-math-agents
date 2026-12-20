import OMAStatements.S_oeis_a365059

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a365059.R1: the sopf-multiple permutation of the integers at least 2 split three ways

A365059 has `a 1 = 2`, and each later term is the smallest positive number not used yet that is
a multiple of `sopf (a (n-1))`, the sum of the distinct prime factors of the previous term
(A008472). The entry conjectures that the sequence is a permutation of the integers `≥ 2`, which
the statement writes as `Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}`.

The three components:

* `H1` (codomain): every term is at least 2. `sopf` of a term is at least 2 and 1 is not a
  multiple of it, so the only thing to establish is that the `sInf` is attained: `sopf` has
  infinitely many multiples, so unused ones remain. (A missing candidate would give 0, which is
  also outside the target set.)
* `H2` (distinctness): no term repeats, since `m ∉ l` is required.
* `H3` (range): every integer `m ≥ 2` occurs. This is the open core. The value 1 is deliberately
  outside the target set, matching the entry's data, which never contain 1.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a365059_R1

open OMA.S_oeis_a365059

/-- Every term is at least 2: the set of unused multiples is never empty. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

/-- No value repeats. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every integer greater than 1 occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a365059.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a365059_R1
