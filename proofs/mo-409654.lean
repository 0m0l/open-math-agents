import OMAStatements.S_mo_409654

theorem OMA.solution : type_of% @OMA.S_mo_409654.main := by
  intro n _
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have : Fact (Module.finrank ℝ E = n + 1) := ⟨by simp [E]⟩
  have : Nonempty ↥(Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact ⟨↥(Metric.sphere (0 : E) 1), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨⟨True, True⟩⟩⟩
