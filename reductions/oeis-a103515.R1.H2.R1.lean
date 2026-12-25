import OMAReductions.R_oeis_a103515_R1

namespace OMA.R_oeis_a103515_R1_H2_R1

/-- Primorial-dyadic roughness sieve: for `k > 10` and every `n : ℕ`, `p_k# * 2^n - 1` has no prime divisor `≤ p_k`, so primality reduces to trial division by primes `q > p_k` with `q^2 ≤ p_k# * 2^n - 1`. -/
def H1 : Prop :=
  ∀ k n : ℕ, 10 < k →
    (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
      q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1 →
      ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1) →
    (primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1).Prime

/-- Existence of `n : ℕ` for `k > 10` such that `p_k# * 2^n - 1` has no prime factor in `(p_k, √(p_k# * 2^n - 1)]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 < k →
    ∃ n : ℕ, ∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
      q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1 →
      ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a103515_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hsieve⟩ := h2 k hk
  exact ⟨n, h1 k n hk hsieve⟩

end OMA.R_oeis_a103515_R1_H2_R1
