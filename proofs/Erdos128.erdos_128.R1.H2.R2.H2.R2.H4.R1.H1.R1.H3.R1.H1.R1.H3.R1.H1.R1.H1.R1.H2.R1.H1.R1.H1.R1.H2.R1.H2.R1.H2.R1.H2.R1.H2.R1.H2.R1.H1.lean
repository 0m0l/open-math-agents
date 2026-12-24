import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Eliminate one variable from three rational bounds. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a l L m s C x y X Y ha hl hL hrow hx hy
  have hrow' := mul_le_mul_of_nonneg_left hrow ha.le
  have hL' := mul_le_mul_of_nonneg_left hL.le hl
  have hx' := mul_lt_mul_of_pos_left hx ha
  have hy' := mul_lt_mul_of_pos_left hy ha
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hL, hrow']
  · linarith only [hL', hx']
  · linarith only [hL', hy']
