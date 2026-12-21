import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro u v hv h
  have := Nat.pow_le_pow_left ((Nat.pow_lt_pow_iff_left (by norm_num)).1 (by omega : v ^ 3 < u ^ 3)) 3
  nlinarith [Nat.pos_of_ne_zero hv]
