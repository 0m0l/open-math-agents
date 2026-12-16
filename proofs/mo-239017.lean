import OMAStatements.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  constructor
  · simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_const_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  · norm_num