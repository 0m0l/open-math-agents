import OMAReductions.R_oeis_a343391_R1

-- Shorter proof: ported from the twin step oeis-a066888.R1.H1 (identical hypothesis statement).
theorem OMA.solution : OMA.R_oeis_a343391_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
