import OMAStatements.S_mo_306032

open OMA.S_mo_306032

theorem OMA.solution : type_of% @OMA.S_mo_306032.main := by
  intro n A B
  exact ⟨Matrix.det_mul A B, Matrix.det_transpose A, Matrix.isUnit_iff_isUnit_det A⟩
