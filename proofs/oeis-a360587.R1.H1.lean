import OMAReductions.R_oeis_a360587_R1

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k hk1 hk40
  interval_cases k <;> decide +kernel
