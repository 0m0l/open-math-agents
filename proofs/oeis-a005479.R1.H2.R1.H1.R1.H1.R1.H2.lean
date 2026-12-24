import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro t ht _ hm
  exfalso
  obtain ⟨k, hk⟩ := ht
  omega
