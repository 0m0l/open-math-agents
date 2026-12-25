import OMAReductions.R_oeis_a359868_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a359868_R1_H2_R1.H1 := by
  intro p _ hp h
  subst p
  have hp := h.1.eq_two_or_odd
  omega
