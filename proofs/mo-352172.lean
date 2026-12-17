import OMAStatements.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact ((((hasDerivAt_id' t).const_mul 3).mul_const x).const_sub (x ^ 3)).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3 * t))).congr_deriv
      (by norm_num <;> ring)
  · exact (((hasDerivAt_pow 2 x).const_mul 3).sub_const (3 * t)).congr_deriv (by norm_num <;> ring)
