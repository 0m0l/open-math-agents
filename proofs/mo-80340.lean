import OMAStatements.S_mo_80340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_80340.main := by
  intro k m A U B hA hB h
  exact Matrix.add_mul_mul_inv_eq_sub A U B U.transpose hA hB h
