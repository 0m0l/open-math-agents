import OMAStatements.S_mo_25052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25052.main := by
  intro n s
  exact convexHull_eq_union
