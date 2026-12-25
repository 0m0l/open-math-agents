import OMAReductions.R_mse_2700254_R1

/-!
Split tail 1000 ≤ M at M = 2000.
-/

namespace OMA.R_mse_2700254_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M ≤ 2000 → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 2000 < M → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

theorem main : H1 → H2 → OMA.R_mse_2700254_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 2000
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_mse_2700254_R1_H2_R1
