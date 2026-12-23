import OMAStatements.S_oeis_a258195

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a258195.R1: the odd-prime permutation split into codomain, distinctness and range

A258195: `f(1) = 1` and `f(n) = f(n-1) <+> n`, where `a <+> b` is the odd part of
`oddpart a + oddpart b`; `a(n)` is the `n`-th prime value of `f` in order of first occurrence. The
entry conjectures that this is a permutation of the odd primes, `Set.BijOn a (Set.Ici 1)
{p | p.Prime ∧ p ≠ 2}`.

The three components of `Set.BijOn` are:

* `H1` (codomain): every term is an odd prime. Every value of `f` is odd because `<+>` takes an odd
  part, so `2` cannot appear; the content is that the `n`-th prime value of `f` exists for every
  `n`, since `Nat.nth` returns the junk value `0` when it does not.
* `H2` (distinctness): a term is picked at its first occurrence among the prime values of `f`, so
  equal terms force equal indices.
* `H3` (range): every odd prime occurs as a value of `f`. This is the open part: the recursion only
  mixes odd parts, and no argument is known that reaches every odd prime.

`main` repacks the definition of `Set.BijOn`.
-/

namespace OMA.R_oeis_a258195_R1

open OMA.S_oeis_a258195

/-- Every term is an odd prime: the codomain half of the permutation claim. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {p : ℕ | p.Prime ∧ p ≠ 2}

/-- No odd prime occurs twice: indices of equal terms coincide. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every odd prime is a term. The open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {p : ℕ | p.Prime ∧ p ≠ 2}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a258195.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a258195_R1
