import OMAStatements.S_mo_296902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296902.main := by
  intro E _ _ f N h1 h2 h3
  exact exists_extension_of_le_sublinear f N h1 h2 h3
