import OMAStatements.S_mo_137536
/-- Membership in the torsion subgroup is having finite order, by `CommGroup.mem_torsion`. -/
theorem OMA.solution : type_of% @OMA.S_mo_137536.main := by
  intro G _ g
  exact CommGroup.mem_torsion g
