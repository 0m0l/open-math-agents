import OMAReductions.R_oeis_a075469_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a075469_R1_H2_R1.H1 := by
  intro N _ f
  set F : ZMod N → ℂ := fun x => (f x : ℂ) with hF
  have h3 : ∀ x : ZMod N, ∑ a : ZMod N, (ZMod.stdAddChar (-(a * x)) : ℂ) * ZMod.dft F a
      = ZMod.dft (ZMod.dft F) x := by
    intro x
    rw [ZMod.dft_apply (ZMod.dft F) x]
    simp only [smul_eq_mul]
  have key : ∑ a : ZMod N, (ZMod.dft F a) ^ 2 = (N : ℂ) * ∑ x : ZMod N, F x * F (-x) := by
    calc ∑ a : ZMod N, (ZMod.dft F a) ^ 2
        = ∑ a : ZMod N, ∑ x : ZMod N, F x * ((ZMod.stdAddChar (-(a * x)) : ℂ) * ZMod.dft F a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq]
          nth_rewrite 1 [ZMod.dft_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_eq_mul, mul_comm a x]
          ring
      _ = ∑ x : ZMod N, F x * ∑ a : ZMod N, (ZMod.stdAddChar (-(a * x)) : ℂ) * ZMod.dft F a := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ x : ZMod N, F x * ZMod.dft (ZMod.dft F) x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [h3 x]
      _ = (N : ℂ) * ∑ x : ZMod N, F x * F (-x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [ZMod.dft_dft] <;> ring
  have hc := congrArg Complex.re key
  rw [Complex.re_sum] at hc
  have h4 : (N : ℂ) * ∑ x : ZMod N, F x * F (-x) = (((N : ℝ) * ∑ x : ZMod N, f x * f (-x) : ℝ) : ℂ) := by
    simp only [hF]
    push_cast
    try rfl
  rw [h4, Complex.ofReal_re] at hc
  exact hc
