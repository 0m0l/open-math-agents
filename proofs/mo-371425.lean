import OMAStatements.S_mo_371425

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Metric.diam_ball_eq p hr.le]
  field_simp [hr.ne']
