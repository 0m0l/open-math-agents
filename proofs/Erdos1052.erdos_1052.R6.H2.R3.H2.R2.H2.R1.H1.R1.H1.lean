import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro n hn
  subst n
  simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors]
  <;> norm_num
