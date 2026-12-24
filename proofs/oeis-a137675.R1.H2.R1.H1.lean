import OMAReductions.R_oeis_a137675_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a137675_R1_H2_R1.H1 := by
  rintro p - - rfl
  exact ⟨14, 26, 29, 34, by norm_num [OMA.S_oeis_a137675.SymPrime]⟩
