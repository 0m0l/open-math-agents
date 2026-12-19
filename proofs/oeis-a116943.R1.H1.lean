import OMAReductions.R_oeis_a116943_R1

-- The original finite verification on main checked the interval as a finset.
-- The two bounds already restrict the variable to exactly those cases.
theorem OMA.solution : OMA.R_oeis_a116943_R1.H1 := by
  intro n upper lower
  interval_cases n <;> decide +kernel
