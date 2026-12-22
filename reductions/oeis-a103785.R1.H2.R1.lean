import OMAReductions.R_oeis_a103785_R1

namespace OMA.R_oeis_a103785_R1_H2_R1

open OMA.S_oeis_a103785

/-- Bitwise-complement primorial partition sieve: for `n > 20` and `k < 2^n`, each of the first `n` primes divides exactly one of `a019565(2^n - 1 - k)` and `a019565(k)`, so their sum has no prime factor `≤ p_n` and is prime whenever no prime `q > p_n` with `q^2 ≤ sum` divides it. -/
def H1 : Prop :=
  ∀ n k : ℕ, 20 < n → k < 2 ^ n →
    (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (n - 1) < q →
      q ^ 2 ≤ a019565 (2 ^ n - 1 - k) + a019565 k →
      ¬ q ∣ a019565 (2 ^ n - 1 - k) + a019565 k) →
    (a019565 (2 ^ n - 1 - k) + a019565 k).Prime

/-- Existence of `k < 2^n` (`n > 20`) whose bitwise-complement `a019565` sum survives prime trial division above `p_n` up to `√(a019565(2^n - 1 - k) + a019565(k))`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 < n →
    ∃ k : ℕ, k < 2 ^ n ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (n - 1) < q →
        q ^ 2 ≤ a019565 (2 ^ n - 1 - k) + a019565 k →
        ¬ q ∣ a019565 (2 ^ n - 1 - k) + a019565 k)

theorem main : H1 → H2 → OMA.R_oeis_a103785_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hk, hsieve⟩ := h2 n hn
  exact ⟨k, hk, h1 n k hn hk hsieve⟩

end OMA.R_oeis_a103785_R1_H2_R1
