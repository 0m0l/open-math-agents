import OMAReductions.R_oeis_a067182_R1_H2_R1

/-! The boundary case: `r` runs over the finite interval `[256, 300)`. -/

theorem OMA.solution : OMA.R_oeis_a067182_R1_H2_R1.H1 := by
  intro r hr hge hlt
  interval_cases r <;> decide +kernel
