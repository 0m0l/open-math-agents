import OMAStatements.S_oeis_a006218

-- Credit: @oh-meh
open OMA.S_oeis_a006218 Finset

-- Reflect x to m = n - x, extend a m to the sum over d in Icc 1 n, then the lengths l for fixed (x, d) form Ico 2 ((n-x)/d+2).
theorem OMA.solution : type_of% @OMA.S_oeis_a006218.main := fun n _ => by
  simp only [T, card_filter, sum_product]
  apply sum_nbij' (n - ·) (n - ·) <;> intro x _
  any_goals simp at *; omega
  rw [a, sum_subset (Icc_subset_Icc_right (n.sub_le x)) fun d _ _ => by simp_all]
  refine sum_congr rfl fun d hd => ?_
  rw [← card_filter]
  convert Nat.card_Ico 2 ((n-x)/d+2) using 2
  ext l
  simp at *
  have := Nat.le_div_iff_mul_le hd.1 (x := l-1) (y := n-x)
  have := Nat.div_le_self (n-x) d
  omega
  rfl
