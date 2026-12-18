import OMAStatements.S_mo_273131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273131.main := by
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  refine ⟨⟨fun _ => 1, differentiable_const _, fun z m n => by simp, ?_⟩, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  refine ⟨fun m _ => (-1 : ℂ) ^ m, ?_, ⟨fun z => Complex.exp (Real.pi * Complex.I * (z.re : ℂ)), ?_, ?_, ?_⟩, ?_⟩
  · intro m n p q; simp only; rw [zpow_add₀ hm1]
  · fun_prop
  · intro z; exact Complex.exp_ne_zero _
  · intro z m n
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    push_cast
    rw [show (Real.pi : ℂ) * Complex.I * ((z.re : ℂ) + (m : ℂ)) =
        Real.pi * Complex.I * (z.re : ℂ) + (m : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    ring
  · rintro ⟨f, hf, he, hne⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hb : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      set m : ℤ := ⌊z.re⌋
      set n : ℤ := ⌊z.im⌋
      set w : ℂ := z - m - n * Complex.I with hw
      have h1 := he w m n
      have hz : w + m + n * Complex.I = z := by rw [hw]; ring
      rw [hz] at h1
      rw [h1, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      apply hC
      rw [Metric.mem_closedBall, dist_zero_right]
      have hre : w.re = z.re - m := by rw [hw]; simp
      have him : w.im = z.im - n := by rw [hw]; simp
      have a1 := Int.floor_le z.re
      have a2 := Int.lt_floor_add_one z.re
      have a3 := Int.floor_le z.im
      have a4 := Int.lt_floor_add_one z.im
      have b1 : |w.re| ≤ 1 := by rw [abs_le, hre]; constructor <;> linarith
      have b2 : |w.im| ≤ 1 := by rw [abs_le, him]; constructor <;> linarith
      have := Complex.norm_le_abs_re_add_abs_im w
      linarith
    have hc : ∀ z, f z = f 0 := fun z => hf.apply_eq_apply_of_bounded hb z 0
    have h1 := he 0 1 0
    rw [hc] at h1
    simp at h1
    apply hne
    funext z
    rw [hc z]
    simp only [Pi.zero_apply]
    linear_combination h1 / 2
