import OMAStatements.S_mo_404251

theorem OMA.solution : type_of% @OMA.S_mo_404251.main := by
  intro a b t v ht hv
  subst ht hv
  refine ⟨by ring, by ring, ⟨fun h => by omega, fun h => by omega⟩,
    ⟨fun h => by omega, fun h => by omega⟩, fun k => by push_cast; ring⟩
