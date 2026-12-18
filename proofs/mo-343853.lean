import OMAStatements.S_mo_343853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343853.main := by
  intro f hf
  exact Rat.AbsoluteValue.equiv_real_or_padic f hf
