import OMAStatements.S_mo_406597

theorem OMA.solution : type_of% @OMA.S_mo_406597.main := by
  intro p h a b
  interval_cases p <;> norm_num at h <;> decide +kernel
