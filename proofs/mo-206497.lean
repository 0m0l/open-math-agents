import OMAStatements.S_mo_206497

theorem OMA.solution : type_of% @OMA.S_mo_206497.main := by
  intro q v m k c a hq hv hc he
  exact antitone_of_hasDerivAt_nonpos (f' := fun t => -(2 * c * v t ^ 2)) (fun t =>
    ((((hv t).fun_pow 2).const_mul m).fun_add (((hq t).fun_pow 2).const_mul k)).congr_deriv
      (by simp; linear_combination (2 * v t) * he t))
    fun t => neg_nonpos.2 (by positivity)
