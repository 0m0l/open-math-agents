import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2_H2_R1.H1 := by
  intro n hn _
  open OMA.R_Erdos1052_erdos_1052_R2 in
    obtain ⟨hp, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
    exact ⟨hp, (sum_udiv_eq_prod hp.ne').symm.trans hs⟩
