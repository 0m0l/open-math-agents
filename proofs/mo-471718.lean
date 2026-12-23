import OMAStatements.S_mo_471718


theorem OMA.solution : type_of% @OMA.S_mo_471718.main := by
  intro n f f' a hf
  exact ⟨hf.localInverse f f' a, hf.eventually_left_inverse, hf.eventually_right_inverse⟩
