import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro n _
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
    constructor
    · intro h
      obtain ⟨hn, hs⟩ := sum_udiv_of_isUnitaryPerfect h
      exact ⟨hn, (sum_udiv_eq_prod hn.ne').symm.trans hs⟩
    · rintro ⟨hn, hs⟩
      refine ⟨?_, hn⟩
      have he := sum_udiv_eq_sum_proper_add hn.ne'
      rw [sum_udiv_eq_prod hn.ne', hs] at he
      omega

