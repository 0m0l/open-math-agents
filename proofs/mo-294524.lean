import OMAStatements.S_mo_294524

-- Problem: MO 294524 (the Euler product of the Riemann zeta function)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_294524.main := by
  intro s hs
  exact riemannZeta_eulerProduct_tprod hs
