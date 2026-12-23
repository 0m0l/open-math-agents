import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  subst n
  norm_num [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors]
