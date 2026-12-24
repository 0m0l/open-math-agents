import OMAStatements.S_mo_483607
/-- Both are positivity of im on the upper half plane. -/
theorem OMA.solution : type_of% @OMA.S_mo_483607.main := by
  intro z g
  exact ⟨z.im_pos, (g • z).im_pos⟩
