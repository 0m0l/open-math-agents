import OMAStatements.S_mo_145804

open OMA.S_mo_145804

theorem OMA.solution : type_of% @OMA.S_mo_145804.main := by
  intro s hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  exact eq_one_div_of_mul_eq_one_right h
