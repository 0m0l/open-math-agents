import OMAReductions.R_oeis_a360209_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a360209_R1_H1_R1.H1 := by
  rintro k _ rfl
  exact ⟨1, le_rfl, rfl⟩
