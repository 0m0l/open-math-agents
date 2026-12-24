import OMAStatements.S_mo_226309

theorem OMA.solution : type_of% @OMA.S_mo_226309.main := by
  intro α hα P nonneg recurrence j hj
  have jNonneg : 0 ≤ α * P j := by
    rw [recurrence j hj]
    exact Finset.sum_nonneg (fun i _ => nonneg i)
  exact le_antisymm (nonpos_of_mul_nonneg_right jNonneg hα) (nonneg j)
