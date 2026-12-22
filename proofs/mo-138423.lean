import OMAStatements.S_mo_138423

open OMA.S_mo_138423

theorem OMA.solution : type_of% @OMA.S_mo_138423.main := by
  intro X Y D
  exact ⟨D.ample_large, D.not_ample_b0, D.ample_of_gen⟩
