import OMAStatements.S_mo_67532

open OMA.S_mo_67532

theorem OMA.solution : type_of% @OMA.S_mo_67532.main := by
  intro D
  rw [D.index_eq, D.kerDim_eq_one, D.cokerDim_eq_zero, D.integralCh1_eq_two]
  norm_num
