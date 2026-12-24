import OMAReductions.R_mse_1464339_R1_H2_R1

/-!
Split tail 50000 < p at p = 50500.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 50000 < p → p ≤ 50500 → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 50500 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1
  by_cases hle : p ≤ 50500
  · exact h1 p hp hp1 hle
  · exact h2 p hp (by omega)

end OMA.R_mse_1464339_R1_H2_R1_H2_R1
