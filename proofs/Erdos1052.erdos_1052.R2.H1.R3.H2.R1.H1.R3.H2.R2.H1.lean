import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2

-- Shorter proof of step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2.H1
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := fun s h => by
  rw [Finset.mul_sum]
  constructor <;> gcongr with p hp <;> have : (1 : ℚ) ≤ p := by exact_mod_cast h p hp
  all_goals field_simp; linarith
