import OMAStatements.S_mo_155162

theorem OMA.solution : type_of% @OMA.S_mo_155162.main := by
  intro n k hk
  exact MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℚ k hk
