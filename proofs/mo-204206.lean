import OMAStatements.S_mo_204206

theorem OMA.solution : type_of% @OMA.S_mo_204206.main := by
  intro n
  simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin n))
