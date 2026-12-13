import OMAReductions.R_oeis_a066888_R1

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
