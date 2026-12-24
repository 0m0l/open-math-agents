import OMAReductions.R_mse_5008052_R1_H2_R1

/-!
Split tail 30000 < p at p = 30300.
-/

namespace OMA.R_mse_5008052_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → p ≤ 30300 → p % 4 ≠ 1 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30300 < p → p % 4 ≠ 1 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

theorem main : H1 → H2 → OMA.R_mse_5008052_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1 hm
  by_cases hle : p ≤ 30300
  · exact h1 p hp hp1 hle hm
  · exact h2 p hp (by omega) hm

end OMA.R_mse_5008052_R1_H2_R1_H2_R1
