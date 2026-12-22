import OMAStatements.S_mo_162254
import Mathlib

open OMA.S_mo_162254

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  norm_num [Fin.sum_univ_two, terminalV₁, terminalV₂, jumpK₁, jumpK₂, jumpX]
