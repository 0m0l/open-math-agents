import OMAReductions.R_oeis_a087676_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a087676_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a087676_R1_H1_R1_H1_R1_H2_R1.H1
  intro n _ h1 h2
  exfalso
  omega
