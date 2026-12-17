import OMAStatements.S_mo_204206
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_204206.main := by
  intro n
  have := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin n)
  simpa using this
