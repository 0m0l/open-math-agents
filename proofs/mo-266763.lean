import OMAStatements.S_mo_266763

-- V is a subsingleton, so B is discrete (ChartedSpace.discreteTopology) and every map on it is smooth.
theorem OMA.solution : type_of% @OMA.S_mo_266763.main := by
  intro _ _ V _ _ _ h B _ _
  have := Module.finrank_zero_iff.1 h
  have := ChartedSpace.discreteTopology V B
  intros
  exact ⟨this, Subtype.val_injective, fun f => ⟨⟨f, contMDiff_of_discreteTopology⟩, rfl⟩⟩
