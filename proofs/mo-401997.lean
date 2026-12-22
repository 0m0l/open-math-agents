import OMAStatements.S_mo_401997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401997.main := by
  intro f hf
  exact Complex.exists_root hf
