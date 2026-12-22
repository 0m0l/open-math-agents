import OMAStatements.S_mo_448374
/-- IsClosed.isCompact. -/
theorem OMA.solution : type_of% @OMA.S_mo_448374.main := by
  intro X _ _ s hs
  exact hs.isCompact
