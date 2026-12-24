import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro r heven _ hmod
  obtain ⟨k, rfl⟩ := heven
  omega
