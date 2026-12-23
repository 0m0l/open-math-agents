import OMAStatements.S_mo_347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  have hnd : ¬ DiscreteTopology ℝ := by
    intro h
    have := PreconnectedSpace.trivial_of_discrete (X := ℝ)
    exact not_subsingleton ℝ this
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hnd, hnd, ContinuousMap.id ℝ, ?_⟩
  intro X _ _ _ K hK
  exact hK
