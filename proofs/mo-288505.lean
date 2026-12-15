import OMAStatements.S_mo_288505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  rw [← Finset.sum_mul_sum]
  rcases lt_or_ge m n with hmn | hmn
  · rw [min_eq_left hmn.le] at h
    rw [FiniteField.sum_pow_lt_card_sub_one K m h, zero_mul]
  · rw [min_eq_right hmn] at h
    rw [FiniteField.sum_pow_lt_card_sub_one K n h, mul_zero]
