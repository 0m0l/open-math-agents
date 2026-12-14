import OMAStatements.S_mo_407697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407697.main := by
  intro d h0 hd
  exact Pell.exists_of_not_isSquare h0 hd
