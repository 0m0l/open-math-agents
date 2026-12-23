import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1.H3 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨WithLp.toLp 2 ![c, 0], WithLp.toLp 2 ![1, 1], fun p hp => ⟨p 1, ?_⟩⟩
  ext i
  fin_cases i
  · simp; linarith [hS p hp]
  · simp
