import OMAStatements.S_mo_501750
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_501750.main := by
  intro ι _ a ha X hX
  have he i : ∑ n ∈ Finset.Icc 1 X, (if n = 1 then (1 : ℂ) else 0) * a i n = 1 := by simp [ha, hX]
  refine ⟨fun n => if n = 1 then 1 else 0, fun n hn => if_neg hn, by simp [apply_ite, hX], by simp only [he]; simp [summable_const_iff], by simp only [he]; simp [summable_const_iff], fun M => ?_⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (⌈|M|⌉₊ + 1)
  simp only [he]
  refine ⟨s, ?_, ?_⟩ <;> simp only [Finset.sum_const, hs, nsmul_eq_mul, mul_one, Complex.norm_natCast, norm_one, one_pow] <;> push_cast <;> nlinarith [Nat.le_ceil |M|, le_abs_self M]
