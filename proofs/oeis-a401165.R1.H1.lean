import OMAReductions.R_oeis_a401165_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a401165_R1.H1 := by
  intro q D hq hq'
  have hf : False := by omega
  exact hf.elim
