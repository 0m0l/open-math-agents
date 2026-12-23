import OMAStatements.S_oeis_a264100
import Mathlib

open OMA.S_oeis_a264100 Finset

-- The first difference is endingWeight; its jump keeps exactly the divisors.
theorem OMA.solution : type_of% @OMA.S_oeis_a264100.main := by
  intro n
  simp only [totalLength, sum_range_succ, Nat.add_sub_cancel_left, endingWeight]
  rw [Nat.add_sub_add_left]
  simp_rw [Nat.succ_div, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun k => (k+1)*(n/k))]
  simp [← Ico_succ_right_eq_Icc, Nat.divisors, sum_add_distrib, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
