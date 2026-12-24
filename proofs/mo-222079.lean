import OMAStatements.S_mo_222079

-- Credit: @GusEllerm

theorem OMA.solution : type_of% @OMA.S_mo_222079.main := by
  intro g h d b hh hd hrh
  refine ⟨by linarith, ⟨fun hb => by linarith, fun hg => by linarith⟩, fun hb => by nlinarith⟩
