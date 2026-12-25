import OMAReductions.R_oeis_a103794_R1

namespace OMA.R_oeis_a103794_R1_H2_R1

open OMA.S_oeis_a103794

/-- Cyclotomic congruence sieve for `b^p - (b - 1)^p` (`p = nthPrime n`, `n > 15`, `b ≥ 2`): every prime divisor `q` satisfies `q ≡ 1 (mod p)` (`p ∣ q - 1`), reducing primality to trial division by primes `q` with `q % p = 1` and `q^2 ≤ b^p - (b - 1)^p`. -/
def H1 : Prop :=
  ∀ n b : ℕ, 15 < n → 2 ≤ b →
    (∀ q : ℕ, q.Prime → q % nthPrime n = 1 →
      q ^ 2 ≤ b ^ nthPrime n - (b - 1) ^ nthPrime n →
      ¬ q ∣ b ^ nthPrime n - (b - 1) ^ nthPrime n) →
    Nat.Prime (b ^ nthPrime n - (b - 1) ^ nthPrime n)

/-- Existence of `b ≥ 2` for `n > 15` such that `b^(nthPrime n) - (b - 1)^(nthPrime n)` has no prime divisor `q ≡ 1 (mod nthPrime n)` up to its square root. -/
def H2 : Prop :=
  ∀ n : ℕ, 15 < n →
    ∃ b : ℕ, 2 ≤ b ∧
      (∀ q : ℕ, q.Prime → q % nthPrime n = 1 →
        q ^ 2 ≤ b ^ nthPrime n - (b - 1) ^ nthPrime n →
        ¬ q ∣ b ^ nthPrime n - (b - 1) ^ nthPrime n)

theorem main : H1 → H2 → OMA.R_oeis_a103794_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨b, hb, hsieve⟩ := h2 n hn
  exact ⟨b, hb, h1 n b hn hb hsieve⟩

end OMA.R_oeis_a103794_R1_H2_R1
