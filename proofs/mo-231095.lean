import OMAStatements.S_mo_231095

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA hB
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), smul_mul_smul_comm]
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (abs_pos.mpr hA) c).ne') hA
