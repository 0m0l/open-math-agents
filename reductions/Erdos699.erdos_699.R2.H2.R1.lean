import OMAReductions.R_Erdos699_erdos_699_R2

-- Reduction Erdos699.erdos_699.R2.H2.R1 of step Erdos699.erdos_699.R2.H2
-- Credit: @RainRat
-- Split the i = 3 case by the number of distinct prime factors of n/2 - 1
-- (at most two versus at least three) and by whether 3 divides C(n,3).
-- The card ≤ 2, 3 ∣ C(n,3) case is the two-prime slice already proved in
-- the author's local Erdős 699 project (letter-for-letter port to follow
-- as the H1 step proof once this reduction merges).

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1

/-- Two-prime neighbor case with the restored factor of three. -/
def H1 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  (n / 2 - 1).primeFactors.card ≤ 2 → 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- Two-prime neighbor case without the factor of three. -/
def H2 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  (n / 2 - 1).primeFactors.card ≤ 2 → ¬ 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- Three-or-more-prime neighbor case with the factor of three. -/
def H3 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  2 < (n / 2 - 1).primeFactors.card → 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- Three-or-more-prime neighbor case without the factor of three. -/
def H4 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n / 2 →
  2 < (n / 2 - 1).primeFactors.card → ¬ 3 ∣ n.choose 3 →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos699_erdos_699_R2.H2 := by
  intro h1 h2 h3 h4 n j hj hjn
  by_cases hc : (n / 2 - 1).primeFactors.card ≤ 2
  · by_cases h3dvd : 3 ∣ n.choose 3
    · exact h1 n j hj hjn hc h3dvd
    · exact h2 n j hj hjn hc h3dvd
  · have hc2 : 2 < (n / 2 - 1).primeFactors.card := by omega
    by_cases h3dvd : 3 ∣ n.choose 3
    · exact h3 n j hj hjn hc2 h3dvd
    · exact h4 n j hj hjn hc2 h3dvd

end OMA.R_Erdos699_erdos_699_R2_H2_R1
