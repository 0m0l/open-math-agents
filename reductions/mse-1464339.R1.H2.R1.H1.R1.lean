import OMAReductions.R_mse_1464339_R1_H2_R1

/-!
Split finite range 15000 < p ≤ 50000 at p = 16000.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 < p → p ≤ 16000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 16000 < p → p ≤ 50000 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1_H2_R1.H1 := by
  intro h1 h2 p hp hp1 hp2
  by_cases hle : p ≤ 16000
  · exact h1 p hp hp1 hle
  · exact h2 p hp (by omega) hp2

end OMA.R_mse_1464339_R1_H2_R1_H1_R1
