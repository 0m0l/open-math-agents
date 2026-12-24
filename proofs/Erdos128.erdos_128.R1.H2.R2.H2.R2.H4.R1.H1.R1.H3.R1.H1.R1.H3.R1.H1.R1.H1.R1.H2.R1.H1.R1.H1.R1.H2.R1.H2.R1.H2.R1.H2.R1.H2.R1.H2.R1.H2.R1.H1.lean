import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Eliminate the two anchor edges and the edge count between neighborhoods. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b j L C Q F m x y u v ha hj hx hrow₁ hrow₂ hbound hcut s
  have hs : 0 ≤ s := le_max_left _ _
  have hc : b - 2*j ≤ s := le_max_right _ _
  have hcut' := mul_lt_mul_of_pos_left hcut ha
  have hrow₁' := mul_le_mul_of_nonneg_left hrow₁ (mul_nonneg ha.le hj)
  have hrow₂' := mul_le_mul_of_nonneg_left hrow₂ (mul_nonneg ha.le hj)
  have hbound' := mul_le_mul_of_nonneg_left hbound.le hs
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg ha.le hx)
  nlinarith only [hcut', hrow₁', hrow₂', hbound', hc']
