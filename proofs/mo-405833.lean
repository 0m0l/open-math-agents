import OMAStatements.S_mo_405833

theorem OMA.solution : type_of% @OMA.S_mo_405833.main := by
  intro k _ M _ _ _ _
  haveI : Module.IsTorsionFree (Polynomial k) M := inferInstance
  exact Module.free_of_finite_type_torsion_free'
