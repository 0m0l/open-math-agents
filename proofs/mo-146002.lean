import OMAStatements.S_mo_146002
/-- This is MvPolynomial.mem_symmetricSubalgebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_146002.main := by
  intro σ R _ p
  exact MvPolynomial.mem_symmetricSubalgebra p
