import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2

/-- The primitive divisor theorem at index 2a supplies a prime of order 2a. -/
def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ a ∣ q - 1

/-- Bound the local depth of shifted simple primes shared with the seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∀ r : ℕ, r.Prime → ∃ k : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 → ¬ r ^ k ∣ q - 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3.H2 := by
  intro witness bound c hc hpow hthree hmass r hr
  obtain ⟨k, hk⟩ := bound c hc hpow hthree hmass r hr
  refine ⟨k + c + 1, ?_⟩
  intro a S ha hcard hp hbal hdiv
  obtain ⟨q, hq, hseed, horder⟩ := witness a ha
  have hd := hdiv.trans horder
  rcases FixedCoreBudget.seed_prime_cases (by omega : 0 < a)
      (fun p h => (hp p h).1) (dvd_mul_right (2 ^ a + 1) _) hbal hq hseed with hcore | hS
  · have hqc := Nat.le_of_dvd hc.pos hcore
    have hpos : 0 < q - 1 := by have := hq.two_le; omega
    have hle := Nat.le_of_dvd hpos hd
    have hlt := Nat.lt_pow_self hr.one_lt (n := k + c + 1)
    omega
  · exact hk a S ha hcard hp hbal q hS hseed
      ((pow_dvd_pow r (by omega : k ≤ k + c + 1)).trans hd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2
