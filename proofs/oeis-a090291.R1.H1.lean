import OMAReductions.R_oeis_a090291_R1

-- The same quadratic gives the three prime witnesses 3, 11 and 23.
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a090291_R1.H1 := by
  intro n hn h3
  refine ⟨2 * n * (n + 1) - 1, ?_, ?_, ?_⟩
  · interval_cases n <;> decide
  · interval_cases n <;> decide
  · intro k hk
    interval_cases n <;> interval_cases k <;> decide
