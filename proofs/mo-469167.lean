import OMAStatements.S_mo_469167

instance OMA.capDecidable : DecidablePred OMA.S_mo_469167.IsCap := fun S => by
  unfold OMA.S_mo_469167.IsCap
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · decide +kernel
