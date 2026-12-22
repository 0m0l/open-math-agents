import OMAStatements.S_mo_427079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
