import OMAStatements.S_mo_445547

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  exact Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
