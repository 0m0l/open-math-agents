import OMAStatements.S_mo_433119
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433119.main := by
  intro q a hq h n
  exact Nat.forall_exists_prime_gt_and_modEq n hq h
