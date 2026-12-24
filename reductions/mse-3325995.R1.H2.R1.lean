import OMAReductions.R_mse_3325995_R1

namespace OMA.R_mse_3325995_R1_H2_R1

/-- Coarse approximation regime (`1 / 2 < ε`). -/
def H1 : Prop :=
  ∀ ε : ℝ, (1 : ℝ) / 2 < ε →
    ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ |Real.exp (Real.pi * Real.sqrt (n : ℝ)) - (k : ℝ)| < ε

/-- Fine approximation regime (`0 < ε ≤ 1 / 2`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (1 : ℝ) / 2 →
    ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ |Real.exp (Real.pi * Real.sqrt (n : ℝ)) - (k : ℝ)| < ε

theorem main : H1 → H2 → OMA.R_mse_3325995_R1.H2 := by
  intro h1 h2 ε hpos
  by_cases hhalf : (1 : ℝ) / 2 < ε
  · exact h1 ε hhalf
  · exact h2 ε hpos (le_of_not_gt hhalf)

end OMA.R_mse_3325995_R1_H2_R1
