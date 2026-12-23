import OMAStatements.S_mo_247882

open OMA.S_mo_247882

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 => ?_, by norm_num⟩
  have h1 : (x - u) ^ 2 ≤ 1 := by nlinarith
  have h2 : (y - v) ^ 2 ≤ 1 := by nlinarith
  linarith
