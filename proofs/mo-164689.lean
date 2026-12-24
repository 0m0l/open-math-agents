import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := fun _ _ hq ha N =>
  Nat.forall_exists_prime_gt_and_modEq N hq.ne' ha
