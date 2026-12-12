import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R2.H2 := by
  intro k hk
  refine ⟨2 * k + 1, by positivity, ?_⟩
  intro ε he hes
  have h : 1 ≤ ε ^ (-k) := by
    rw [Real.rpow_neg he.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos he k) |>.mpr
      (Real.rpow_le_one he.le (by linarith) hk.le)
  rw [show -(2 * k + 1) = (-k + -k) + -1 by ring,
    Real.rpow_add he, Real.rpow_add he, Real.rpow_neg_one, ← sq]
  calc
    _ ≤ (ε ^ (-k)) ^ 2 * 2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_inv_comm₀ (by norm_num) he).mpr
      (by linarith)) (sq_nonneg _)
