import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R1

-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1.H2.R1.H1.lean by @cristianuibar
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R1.H3 := by
  intro n h
  rcases h with ⟨hs, hpos⟩
  refine ⟨hpos, ?_⟩
  have hsum := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hpos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  omega
