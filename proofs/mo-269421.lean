import OMAStatements.S_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [R, Matrix.det_diagonal, Fin.prod_univ_two]
  · simp [S, Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [R, S, Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_three]
