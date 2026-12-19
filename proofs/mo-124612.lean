import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, fun ht => ?_⟩
  · have := ((hasDerivAt_id' t).const_mul (-b)).exp
    exact this.congr_deriv (by ring)
  · rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_assoc, div_self ht, mul_one]
