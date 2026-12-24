import OMAStatements.S_mo_363595

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  apply forall_congr'
  intro n
  rw [← LinearMap.range_le_ker_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top, le_antisymm_iff, and_comm]
