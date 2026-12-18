import OMAStatements.S_mo_188049

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_188049.R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
