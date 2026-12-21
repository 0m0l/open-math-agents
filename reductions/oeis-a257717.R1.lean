import OMAStatements.S_oeis_a257717

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a257717.R1: the union of the two sequences split into odd primality and coverage

A257717 is the greedy sequence of odd-indexed primes (`p_1 = 2`, so index parity is read through
`Nat.count Nat.Prime p`), starting 5, 11, extended by the least prime of that parity not used earlier
whose sum with the last two terms is prime; A257716 is the same construction on even-indexed primes,
starting 3, 7. The entry conjectures that the union of the two sequences is A065091, the odd primes,
stated here as the equality of `{p | ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n}` with
`{p | p.Prime ∧ p ≠ 2}`.

The two inclusions:

* `H1` (union ⊆ odd primes): every term of either sequence is a prime different from 2. Both builds
  admit only primes, the parity condition keeps the index even or odd respectively, and the seeds
  5, 11, 3, 7 are odd primes; so this is the easy inclusion, but it still has to rule out the junk
  value of the `sInf` and the prime 2.
* `H2` (odd primes ⊆ union): every odd prime appears in one of the two sequences. This is the
  covering claim and the substantive direction: the rule picks primes by index parity and by a sum
  condition, and nothing in it says that the odd primes are exhausted. The statement file notes that
  the conjecture does not claim the two sequences are disjoint, and this reduction does not either.

`main` is `Set.Subset.antisymm`.
-/

namespace OMA.R_oeis_a257717_R1

open OMA.S_oeis_a257717

/-- Every term of either sequence is an odd prime: the easy inclusion. -/
def H1 : Prop :=
  {p : ℕ | ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n} ⊆ {p : ℕ | p.Prime ∧ p ≠ 2}

/-- Every odd prime occurs in one of the two sequences: the covering claim. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ p ≠ 2} ⊆ {p : ℕ | ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257717.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a257717_R1
