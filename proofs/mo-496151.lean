import OMAStatements.S_mo_496151

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f
  exact Function.cantor_surjective f
