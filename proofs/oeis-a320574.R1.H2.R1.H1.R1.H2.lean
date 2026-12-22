import OMAReductions.R_oeis_a320574_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  subst hn
  decide +kernel
