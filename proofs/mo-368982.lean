import OMAStatements.S_mo_368982

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  rw [MvPolynomial.ext_iff]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
