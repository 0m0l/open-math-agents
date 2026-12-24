import OMAStatements.S_mo_473321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473321.main := by
  intro R _ x d h F
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, h]
  · simp [F]
  · simp [F]
