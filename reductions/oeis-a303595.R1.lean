import OMAStatements.S_oeis_a303595

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a303595.R1: the prime-index map into the positive integers split into values, distinctness and range

A294994 starts at 2 and then takes the least prime not used that has binary Hamming distance at
most 2 from the previous term. A303595(n) is the index of the `n`-th prime in A294994, or -1 if
that prime never appears, and N. J. A. Sloane conjectures that A303595 is a permutation of the
positive integers. The statement writes this as `Set.BijOn a {n | 1 ≤ n} {z : ℤ | 1 ≤ z}`: `a` is
`ℤ`-valued and -1 is its only non-positive value, so this is exactly the claim that the map to
the positive integers is a bijection.

The three components, and which one carries the difficulty:

* `H1` (codomain): every value is at least 1, i.e. the `-1` branch is never taken: every prime
  occurs somewhere in A294994. This is the substantial half of the conjecture — the walk on the
  primes at Hamming distance at most 2 has to visit each prime.
* `H2` (distinctness): if `a n = a m` then `n = m`. Distinct primes are distinct values, and the
  index recorded is the least occurrence of the value, so two different primes cannot share it.
* `H3` (range): every positive integer `z` occurs as `a n`. Each position `z` of A294994 holds a
  prime, and the terms are distinct, so `z` is the least occurrence of its own value. This half
  is bookkeeping once distinctness is known.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a303595_R1

open OMA.S_oeis_a303595

/-- Every value is at least 1: every prime occurs in A294994 (the -1 fallback is never taken). -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {z : ℤ | 1 ≤ z}

/-- Distinct primes get distinct first-occurrence indices. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive index is the first occurrence of its prime. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {z : ℤ | 1 ≤ z}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a303595.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a303595_R1
