import OMAStatements.S_mo_279946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279946.main := by
  intro n v
  exact Matrix.det_vandermonde_ne_zero_iff
