import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R2.H1 := by
  intro n hn
  by_contra! h
  have hlt : n < 6 := by omega
  interval_cases n <;>
    exact (show ¬ Erdos1052.IsUnitaryPerfect _ from by
      unfold Erdos1052.IsUnitaryPerfect
      decide) hn
