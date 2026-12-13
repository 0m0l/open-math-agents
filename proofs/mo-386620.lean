import OMAStatements.S_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ?_, ?_⟩
  · simp only [OMA.S_mo_386620.omega, Matrix.trace, Matrix.diag, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨by ring, by ring, by ring⟩
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1, 0, 0; 0, 0, 0; 0, 0, -1], ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_386620.omega, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_three]
