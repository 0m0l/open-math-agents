import OMAStatements.S_mo_132441
/-- The dual is complete since ℝ is; the bound is `ContinuousLinearMap.le_opNorm`. -/
theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩
