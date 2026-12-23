import OMAStatements.S_mo_121251

-- Pushed again so the check reruns: the first run ended in a checker fault, with no verdict.
theorem OMA.solution : type_of% @OMA.S_mo_121251.main := fun _ _ _ _ => MeasureTheory.measure_iUnion_null
