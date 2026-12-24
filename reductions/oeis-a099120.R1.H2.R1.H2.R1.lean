import OMAReductions.R_oeis_a099120_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 300.
-/

namespace OMA.R_oeis_a099120_R1_H2_R1_H2_R1

open OMA.S_oeis_a099120

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 300 → Odd k → ¬ k.Prime → ¬ (k + 1).Prime → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) → kempner k ≠ kempner (k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → ¬ k.Prime → ¬ (k + 1).Prime → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) → kempner k ≠ kempner (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a099120_R1_H2_R1.H2 := by
  intro h1 h2 k hk ho hnp hnp1 hex
  by_cases hle : k ≤ 300
  · exact h1 k hk hle ho hnp hnp1 hex
  · exact h2 k (by omega) ho hnp hnp1 hex

end OMA.R_oeis_a099120_R1_H2_R1_H2_R1
