import OMAReductions.R_mse_3325995_R1_H2_R1

theorem OMA.solution : OMA.R_mse_3325995_R1_H2_R1.H1 := by
  intro ε hε
  refine ⟨1, round (Real.exp Real.pi), Nat.one_pos, ?_⟩
  have h1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
  rw [h1, mul_one]
  exact lt_of_le_of_lt (abs_sub_round (Real.exp Real.pi)) hε
