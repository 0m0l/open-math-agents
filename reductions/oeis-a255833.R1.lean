import OMAStatements.S_oeis_a255833

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a255833.R1: the inverse of A166133 split into positive values, distinctness and range

A166133 starts `1, 2, 4` and after a term `p` takes the least divisor of `p^2 - 1` that the
sequence has not used yet; A255833 is its inverse. M. F. Hasler records the conjecture that
A166133 is a permutation of the positive integers, in which case A255833 never takes the value 0
and is the inverse permutation. The statement keeps the underlying claim and writes it as
`Set.BijOn A166133 {n | 1 ≤ n} {m | 1 ≤ m}`.

`Set.BijOn` is a conjunction of three claims, and they are three different pieces of work:

* `H1` (codomain): every term is a positive integer. Each term is the `sInf` of a set of
  positive numbers, so this is the statement that the set is never empty: after any term
  `p ≥ 2` some divisor of `p^2 - 1` is still unused (`p^2 - 1 ≥ 3` has finitely many divisors,
  and only finitely many are used). Were it empty, `sInf` would give the junk value 0.
* `H2` (distinctness): two different positive indices give different values. Each new term is
  required to be absent from the list, so a value once used never returns.
* `H3` (range): every positive integer occurs. This is the open core: the candidates are always
  divisors of the current `p^2 - 1`, a thin sequence of sets, and nothing known forces an
  arbitrary integer into one of them.

No hypothesis mentions the target, another hypothesis or `main`; `main` only repacks the three
components of `Set.BijOn`.
-/

namespace OMA.R_oeis_a255833_R1

open OMA.S_oeis_a255833

/-- Every term is positive: the next divisor always exists, so `sInf` never returns 0. -/
def H1 : Prop :=
  Set.MapsTo A166133 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value is listed twice: each term is chosen outside the earlier ones. -/
def H2 : Prop :=
  Set.InjOn A166133 {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn A166133 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a255833.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a255833_R1
