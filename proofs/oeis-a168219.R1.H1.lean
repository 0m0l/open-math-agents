import OMAReductions.R_oeis_a168219_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a168219_R1.H1 := by
  change (1 + 10 * 1 ^ 3 : ℕ).Prime
  norm_num

