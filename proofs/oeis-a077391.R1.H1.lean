import OMAReductions.R_oeis_a077391_R1

/-! `a 1 = 2` and `a 2 = 11`, both found by direct evaluation. -/

theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  unfold OMA.R_oeis_a077391_R1.H1
  decide +kernel
