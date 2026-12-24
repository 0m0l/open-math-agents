import OMAStatements.S_mo_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [u, Matrix.det_fin_two]
  · have h01 := congrFun (congrFun h 0) 1
    simpa [u] using h01
