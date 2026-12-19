import OMAStatements.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · exact (((hasDerivAt_pow 2 (0:ℝ)).mul ((hasDerivAt_id' (0:ℝ)).sub_const 1)).const_sub
      ((0:ℝ) ^ 2)).congr_deriv (by norm_num)
  · exact ((hasDerivAt_pow 2 (0:ℝ)).sub_const ((0:ℝ) ^ 2 * (0 - 1))).congr_deriv (by norm_num)
