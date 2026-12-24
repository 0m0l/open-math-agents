import OMAStatements.S_mo_381011
/-- The composite of continuous maps is continuous. -/
theorem OMA.solution : type_of% @OMA.S_mo_381011.main := by
  intro X Y Z _ _ _ f g
  exact g.continuous.comp f.continuous
