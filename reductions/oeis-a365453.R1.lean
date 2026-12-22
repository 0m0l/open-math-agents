import OMAStatements.S_oeis_a365453

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a365453.R1: the forward-and-backward common-factor permutation split into codomain, injectivity and range

A365453 is the lexicographically earliest sequence of distinct positive integers such that for
`n > 2`, `a(n)` shares a factor with `a(n-1)`, with `a(n + a(n))`, and, when `a(n) < n`, with
`a(n - a(n))`. The statement file encodes "lexicographically earliest" literally: a prefix is
`Extendable` when it is the beginning of some infinite sequence satisfying the conditions, and each
term is the `sInf` of the values that keep the prefix extendable. Shannon conjectures that the
sequence is a permutation of the positive integers, stated as
`Set.BijOn a {n | 1 ≤ n} {n | 1 ≤ n}`.

The three components:

* `H1` (codomain): every term is at least 1. The value is an `sInf` over `m` with `Extendable`; this
  is the statement that the set is never empty and that 0 is never taken, which is a real condition
  on the extension property rather than a formality.
* `H2` (injectivity): different positive indices give different values. `Valid` contains an `InjOn`
  clause for the extending sequence, and each prefix is a prefix of one, so distinctness transfers
  from the extension to `a`.
* `H3` (range): every positive integer occurs. `Valid` only requires the gcd links; nothing in it
  forces a given integer to be used, and the "extendable" encoding makes the range claim the genuine
  content of the conjecture. This is the open core.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a365453_R1

open OMA.S_oeis_a365453

/-- Every term is at least 1, as an extendable prefix always admits a value. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}

/-- Distinct indices give distinct values. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a365453.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a365453_R1
