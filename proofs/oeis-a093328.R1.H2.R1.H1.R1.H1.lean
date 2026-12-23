import OMAReductions.R_oeis_a093328_R1_H2_R1_H1_R1

/-! For base one, the right-hand side is at least three. -/

theorem OMA.solution : OMA.R_oeis_a093328_R1_H2_R1_H1_R1.H1 := by
  intro n p _ _ _
  rw [one_pow]
  omega
