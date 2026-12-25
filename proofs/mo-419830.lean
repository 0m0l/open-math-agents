import OMAStatements.S_mo_419830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419830.main := by
  refine ⟨fun K _ d hmul => ?_, fun f x hf hfx => (hf.hasDerivAt.log hfx).deriv,
    fun K _ m r x hne => ?_,
    fun K _ d hmul c a hc ha hdc => by simp [hmul, hdc, mul_div_mul_left _ _ hc]⟩
  · have hd1 : d 1 = 0 := by simpa using hmul 1 1
    have hprod : ∀ a b : K, a ≠ 0 → b ≠ 0 → d (a * b) / (a * b) = d a / a + d b / b :=
      fun a b ha hb => by rw [hmul]; field_simp; ring
    refine ⟨hd1, hprod, fun a ha n => ?_, fun a b ha hb => ?_⟩
    · induction n with
      | zero => simp [hd1]
      | succ k ih => rw [pow_succ, hprod _ a (pow_ne_zero k ha) ha, ih]; push_cast; ring
    · have h := hprod (a / b) b (div_ne_zero ha hb) hb
      rw [div_mul_cancel₀ a hb] at h
      exact eq_sub_of_add_eq h.symm
  · intro P
    have h : ∀ i, x - r i ≠ 0 := fun i => sub_ne_zero.2 (hne i)
    have hP : P.eval x ≠ 0 := by simp [P, Polynomial.eval_prod, Finset.prod_ne_zero_iff, h]
    refine ⟨hP, ?_⟩
    rw [div_eq_iff hP, Finset.sum_mul]
    simp [P, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Polynomial.eval_prod]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel_left₀ (h i)]
