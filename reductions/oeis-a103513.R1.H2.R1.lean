import OMAReductions.R_oeis_a103513_R1

namespace OMA.R_oeis_a103513_R1_H2_R1

/-- Half-primorial de Polignac roughness sieve: for `k > 11` and `n ≥ 1` with `2^n + 2 ≤ p_k# / 2`, `p_k# / 2 - 2^n` is odd and coprime to every prime `q ≤ p_k`, reducing primality to primes `q > p_k` with `q^2 ≤ p_k# / 2 - 2^n`. -/
def H1 : Prop :=
  ∀ k n : ℕ, 11 < k → 1 ≤ n →
    2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 →
    (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
      q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
      ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n) →
    (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n).Prime

/-- Existence of `n` for `k > 11` either at `n = 0` or at `n ≥ 1` (`2^n + 2 ≤ p_k# / 2`) surviving prime division above `p_k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 < k →
    (primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 1).Prime ∨
    ∃ n : ℕ, 1 ≤ n ∧ 2 ^ n + 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 ∧
      (∀ q : ℕ, q.Prime → Nat.nth Nat.Prime (k - 1) < q →
        q ^ 2 ≤ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n →
        ¬ q ∣ primorial (Nat.nth Nat.Prime (k - 1)) / 2 - 2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a103513_R1.H2 := by
  intro h1 h2 k hk
  rcases h2 k hk with h0 | ⟨n, hn1, hbound, hsieve⟩
  · exact ⟨0, by simpa using h0⟩
  · exact ⟨n, h1 k n hk hn1 hbound hsieve⟩

end OMA.R_oeis_a103513_R1_H2_R1
