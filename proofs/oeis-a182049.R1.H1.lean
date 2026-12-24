import OMAReductions.R_oeis_a182049_R1

theorem OMA.solution : OMA.R_oeis_a182049_R1.H1 := by
  intro h
  have h9 : 9 ∈ Nat.digits 10 (Nat.factorial 41) := h 9 (by norm_num)
  revert h9
  decide
