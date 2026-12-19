import OMAStatements.S_mo_43580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43580.main := by
  intro n
  exact ArithmeticFunction.vonMangoldt_sum
