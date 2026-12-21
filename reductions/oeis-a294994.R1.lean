import OMAStatements.S_oeis_a294994

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a294994.R1: the Hamming-distance-two prime sequence split into primality, distinctness and range

A294994: `a(1) = 2`, and each later term is the least prime not already in the sequence whose binary
expansion is at Hamming distance at most 2 from the preceding term (the distance is the number of 1
bits of the bitwise xor). The entry conjectures that the sequence is a permutation of the primes,
`Set.BijOn a {n | 1 ≤ n} {p | p.Prime}`.

The three components:

* `H1` (codomain): every term is prime. The rule only admits primes, so this is the statement that
  the admissible set is never empty and the `sInf` junk value never surfaces.
* `H2` (distinctness): the rule forbids repeats, so equal terms force equal indices.
* `H3` (range): every prime occurs. Neighbours in the sequence differ in at most two bits, so the
  sequence can be forced into a corner: nothing known excludes a component of the graph on primes
  that the walk never enters. This is the open core.

`main` repacks the definition of `Set.BijOn`.
-/

namespace OMA.R_oeis_a294994_R1

open OMA.S_oeis_a294994

/-- Every term is prime. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

/-- Distinct indices give distinct primes: no prime is used twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every prime occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a294994.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a294994_R1
