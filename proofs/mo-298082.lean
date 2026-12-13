import OMAStatements.S_mo_298082
import Mathlib

open OMA.S_mo_298082


theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c e
  simp only [show c + c - 2*c = 0 by ring, zero_div, MeasureTheory.integral_zero]
