import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R1.H2 := by
  intro p d k hd hprime hgap
  exact OMA.R_Erdos141_erdos_141_R1.cpap hd hprime hgap
