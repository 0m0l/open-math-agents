import OMAStatements.S_mo_99205

theorem OMA.solution : type_of% @OMA.S_mo_99205.main := by
  refine ⟨?_, ?_⟩
  · intro a b hab hdiv
    rcases hdiv with ⟨k, hk⟩
    omega
  · decide
