import OMAStatements.S_mo_384527
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  simp only [Set.mem_ofPred_eq, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]
