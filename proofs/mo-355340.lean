import OMAStatements.S_mo_355340

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  have h := (LinearMap.not_hasEigenvalue_zero_tfae (Matrix.toLin' A)).out 0 3
  rw [h, LinearMap.det_toLin', Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
