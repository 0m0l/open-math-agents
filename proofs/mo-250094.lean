import OMAStatements.S_mo_250094

-- Problem: MO 250094 (the class group of a number field is finite)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_250094.main := by
  intro K _ _
  infer_instance
