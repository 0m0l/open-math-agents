import OMAReductions.R_oeis_a192638_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a192638_R1.H1 := by
  intro N hN
  exact ⟨16, hN, le_rfl, by norm_num, by norm_num⟩
