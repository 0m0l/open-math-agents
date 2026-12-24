import OMAReductions.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1

-- Credit: @Deldor14

theorem OMA.solution : OMA.R_Constant7b_c7b_lower_bound_improved_R1_H2_R1.H2 := by
  intro h
  exact ⟨5 / 2, by norm_num, h⟩
