import OMAReductions.R_oeis_a179328_R1

theorem OMA.solution : OMA.R_oeis_a179328_R1.H2 := by
  intro S hS hne
  exact (hS _ (Nat.sInf_mem hne)).pos
