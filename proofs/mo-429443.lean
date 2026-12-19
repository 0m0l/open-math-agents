import OMAStatements.S_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨Real.isOpenEmbedding_exp.isInducing.eq_induced.symm, fun h => ?_⟩
  · have huc : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp inferInstance) inferInstance
        Real.exp := uniformContinuous_comap
    rw [h] at huc
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 huc 1 one_pos
    have hx := @H (Real.log (2 / δ) + δ / 2) (Real.log (2 / δ))
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, Real.exp_add, Real.exp_log (div_pos two_pos hδ)] at hx
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ / 2)) (div_pos two_pos hδ).le
    have hone : 2 / δ * (δ / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 δ, div_self (mul_pos hδ two_pos).ne']
    rw [mul_add, hone, mul_one] at hm
    linarith [le_abs_self (2 / δ * Real.exp (δ / 2) - 2 / δ)]
