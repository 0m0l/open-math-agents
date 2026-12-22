import OMAReductions.R_oeis_a099120_R1_H1_R1

namespace OMA.R_oeis_a099120_R1_H1_R1_H2_R1

open OMA.S_oeis_a099120

/-- Initial range `1 ≤ k < 24`: square-factor and Kempner divisibility constraints exclude every `k < 24`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 24 → Even k → ¬ k.Prime → ¬ (k + 1).Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) →
    kempner k ≠ kempner (k + 1)

/-- Remaining even composite arguments `24 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 24 ≤ k → Even k → ¬ k.Prime → ¬ (k + 1).Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) →
    kempner k ≠ kempner (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a099120_R1_H1_R1.H2 := by
  intro h1 h2 k hk1 hev hnk hnk1 hex
  by_cases hlt : k < 24
  · exact h1 k hk1 hlt hev hnk hnk1 hex
  · exact h2 k (by omega) hev hnk hnk1 hex

end OMA.R_oeis_a099120_R1_H1_R1_H2_R1
