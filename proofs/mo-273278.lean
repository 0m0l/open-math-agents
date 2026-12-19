import OMAStatements.S_mo_273278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273278.main := by
  intro E F _ _ _ _ _ _ f hf
  exact f.isOpenMap hf
