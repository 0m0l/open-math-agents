import OMAStatements.S_oeis_a303403

-- Reduction oeis-a303403.R1 of A303403: Even numbers that are not the sum of two
-- prime-indexed primes (Bayless-Klyve-Oliveira e Silva conjecture).
-- Credit: @gawydion
-- Splits the conjecture at threshold 100000 into:
--   H1: finite verification for even n with 80612 < n <= 100000,
--   H2: asymptotic symmetric prime-index representation for even n > 100000.

namespace OMA.R_oeis_a303403_R1

private lemma primeIndexedPrime_prime {q : ℕ}
    (hq : OMA.S_oeis_a303403.IsPrimeIndexedPrime q) : q.Prime := by
  obtain ⟨p, _, rfl⟩ := hq
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (p - 1)

private lemma primeIndexedPrime_odd {q : ℕ}
    (hq : OMA.S_oeis_a303403.IsPrimeIndexedPrime q) : Odd q := by
  have hqp : q.Prime := primeIndexedPrime_prime hq
  obtain ⟨p, hp, rfl⟩ := hq
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : 0 < p - 1 := by omega
  have hgt2 : 2 < Nat.nth Nat.Prime (p - 1) := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
    rwa [Nat.nth_prime_zero_eq_two] at hmono
  have hne2 : Nat.nth Nat.Prime (p - 1) ≠ 2 := by omega
  exact hqp.eq_two_or_odd'.resolve_left hne2

/-- Finite range: every even integer `n` with `80612 < n <= 100000` is the sum of two
prime-indexed primes. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 80612 < n → n ≤ 100000 →
    ∃ a b : ℕ, OMA.S_oeis_a303403.IsPrimeIndexedPrime a ∧
      OMA.S_oeis_a303403.IsPrimeIndexedPrime b ∧ n = a + b

/-- Asymptotic range: every even integer `n > 100000` is the sum of two prime-indexed primes
`prime(p) + prime(q)` with prime indices `p <= q`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 100000 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
      Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (q - 1) = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303403.main := by
  intro h1 h2 n heven hgt
  rcases le_or_gt n 100000 with hle | hlarge
  · exact h1 n heven hgt hle
  · obtain ⟨p, q, hp, hq, _, hsum⟩ := h2 n heven hlarge
    exact ⟨Nat.nth Nat.Prime (p - 1), Nat.nth Nat.Prime (q - 1),
      ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hsum.symm⟩

end OMA.R_oeis_a303403_R1
