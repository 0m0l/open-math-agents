import OMAReductions.R_mo_332147_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨13, by norm_num, by norm_num, by norm_num, ?_⟩
  decide +kernel
