import OMAStatements.S_mo_487156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487156.main := by
  intro x h
  exact Real.hasSum_pow_div_log_of_abs_lt_one h
