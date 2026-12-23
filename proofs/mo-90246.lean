import OMAStatements.S_mo_90246

open scoped EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_90246.main := by
  intro V P _ _ _ _ _ p₂ h p₃ _
  exact EuclideanGeometry.angle_add_angle_add_angle_eq_pi p₃ h
