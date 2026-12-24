import OMAReductions.R_mse_2751545_R1_H2_R1_H3_R1

-- Step mse-2751545.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction mse-2751545.R1.H2.R1.H3.R1
-- Credit: @<handle>
-- H1 := ∀ k : ℕ, 999 < k → k ≤ 1200 → (¬ ∃ b : ℤ, 6 * (k : ℤ) + 4 = b ^ 2) → ∃ (t : ℤ) (p : ℕ), p.Prime ∧ (p : ℤ) = 12 * (k : ℤ) + 11 - 18 * t ^ 2

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H3_R1.H1 := by
  exact OMA.R_mse_2751545_R1_H2_R1_H3_R1.H1_holds
