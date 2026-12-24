import OMAStatements.S_mo_343626

theorem OMA.solution : type_of% @OMA.S_mo_343626.main := by
  refine ⟨fun a b c d => ⟨fun h => ⟨0, by omega⟩, fun ⟨k, hk⟩ => by omega⟩, fun z => ?_⟩
  exact ⟨z.toNat, (-z).toNat, by omega⟩
