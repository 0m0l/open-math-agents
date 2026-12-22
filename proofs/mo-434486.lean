import OMAStatements.S_mo_434486

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f h1 h2 h3
  exact convexOn_univ_of_deriv2_nonneg h1 h2 h3
