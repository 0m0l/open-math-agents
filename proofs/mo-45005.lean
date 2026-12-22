import OMAStatements.S_mo_45005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_45005.main := by
  intro n f f' s h1 h2
  exact MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume h1 h2
