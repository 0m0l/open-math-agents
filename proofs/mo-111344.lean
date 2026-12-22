import OMAStatements.S_mo_111344

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := fun A => by simp [Matrix.det_mul, Matrix.det_transpose, sq]
