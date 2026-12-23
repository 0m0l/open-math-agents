import OMAStatements.S_mo_111344

-- Pushed again so the check reruns: the first run ended in a checker fault, with no verdict.
theorem OMA.solution : type_of% @OMA.S_mo_111344.main := fun A => by simp [Matrix.det_mul, Matrix.det_transpose, sq]
