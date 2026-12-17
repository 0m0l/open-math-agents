import OMAStatements.S_mo_395961
import Mathlib

open Polynomial OMA.S_mo_395961 in
theorem OMA.solution : type_of% @OMA.S_mo_395961.main := by
  intro R _ p
  constructor <;> simp [L, B, derivative_mul] <;> ring
