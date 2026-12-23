import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R2_H2_R1_H1_R1.H2 := by
  intro n _
  open OMA.R_Erdos1052_erdos_1052_R7_H2_R2 in
    constructor
    · intro h
      obtain ⟨hn, hs⟩ := sum_udiv_of_isUnitaryPerfect h
      exact ⟨hn, (sum_udiv_eq_prod hn.ne').symm.trans hs⟩
    · rintro ⟨hn, hs⟩
      refine ⟨?_, hn⟩
      have he := Finset.sum_erase_add _ (fun d : ℕ => d) (self_mem_udiv hn.ne')
      rw [← proper_eq_erase, sum_udiv_eq_prod hn.ne', hs] at he
      omega
