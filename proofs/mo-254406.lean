import OMAStatements.S_mo_254406

theorem OMA.solution : type_of% @OMA.S_mo_254406.main := by
  intro X Y _ _ _
  apply isCompact_range
  refine LipschitzWith.continuous (K := 1) ?_
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [NNReal.coe_one, one_mul]
  exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x => le_refl _
