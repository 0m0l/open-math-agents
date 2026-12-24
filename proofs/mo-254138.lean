import OMAStatements.S_mo_254138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    rcases le_total 0 (x (n+1) - x n) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
