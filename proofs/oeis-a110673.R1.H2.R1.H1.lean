import OMAReductions.R_oeis_a110673_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a110673_R1_H2_R1.H1 := by
  intro n _ _ h
  subst h
  exact ⟨251, by norm_num⟩
