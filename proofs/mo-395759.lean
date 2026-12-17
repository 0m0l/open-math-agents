import OMAStatements.S_mo_395759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hf' : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
  have hd : ContDiff ℝ 1 (deriv f) := hf'.deriv'
  have hg : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hd
  have hdc : Continuous (deriv f) := hd.continuous
  have hs : Continuous (fun x => Real.sqrt (1 + (deriv f x) ^ 2)) := by fun_prop
  set L := ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) with hL
  have hLpos : 0 < L := by
    have h1 : ∫ x in a..b, (1 : ℝ) ≤ L := by
      apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (hs.intervalIntegrable a b)
      intro x _
      rw [Real.one_le_sqrt]
      nlinarith [sq_nonneg (deriv f x)]
    simp at h1
    linarith
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (hg.differentiable one_ne_zero) x)
      ((hg.continuous_deriv le_rfl).intervalIntegrable a b)]
  · rw [← hL, div_mul_cancel₀ _ hLpos.ne', sub_self]
  · exact (hg.continuous_deriv le_rfl).intervalIntegrable a b
  · exact (continuous_const.mul hs).intervalIntegrable a b
