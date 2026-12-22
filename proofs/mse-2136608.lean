import OMAStatements.S_mse_2136608

theorem OMA.solution : type_of% @OMA.S_mse_2136608.main := by
  intro k _ n f R K p L
  refine ⟨inferInstance, inferInstance, fun h => ?_⟩
  letI : IsGalois K L := IsGalois.of_separable_splitting_field h
  exact ⟨inferInstance, IsGalois.intermediateFieldEquivSubgroup, fun _ => rfl⟩
