import OMAStatements.S_mo_235697

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro c r hRed hBlue
  linarith only [(abs_le.mp hRed).1, (abs_le.mp hBlue).2]
