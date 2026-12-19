import OMAStatements.S_mo_201419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201419.main := by
  intro k l
  exact Nat.factorial_mul_factorial_dvd_factorial_add k l
