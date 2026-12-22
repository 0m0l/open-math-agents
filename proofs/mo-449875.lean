import OMAStatements.S_mo_449875

open MeasureTheory Set Real intervalIntegral
open OMA.S_mo_449875

theorem OMA.solution : type_of% @OMA.S_mo_449875.main := by
  refine ⟨fun x => by unfold p; positivity, ?_, ?_, ?_⟩
  · have hl : EqOn (fun x : ℝ => (1 / 2 : ℝ) * exp x) p (Iic 0) := by
      intro x hx
      simp [p, abs_of_nonpos (mem_Iic.mp hx)]
    have hr : EqOn (fun x : ℝ => (1 / 2 : ℝ) * exp (-x)) p (Ioi 0) := by
      intro x hx
      simp [p, abs_of_pos (mem_Ioi.mp hx)]
    have il : IntegrableOn p (Iic 0) :=
      IntegrableOn.congr_fun ((integrableOn_exp_Iic 0 : Integrable exp (volume.restrict (Iic (0 : ℝ)))).const_mul (1/2)) hl measurableSet_Iic
    have ir : IntegrableOn p (Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0 : Integrable (fun x : ℝ => exp (-x)) (volume.restrict (Ioi (0 : ℝ)))).const_mul (1/2)) hr measurableSet_Ioi
    rw [← integral_Iic_add_Ioi il ir, ← setIntegral_congr_fun measurableSet_Iic hl,
      ← setIntegral_congr_fun measurableSet_Ioi hr, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_Iic_zero, integral_exp_neg_Ioi_zero]
    norm_num
  · intro h
    have hlog := (h.const_mul 2).log (by simp [p])
    apply not_differentiableAt_abs_zero
    have he : (fun x : ℝ => -log (2 * p x)) = abs := by
      funext x
      simp [p]
    rw [← he]
    exact hlog.neg
  · intro φ hφ hc
    let l : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (deriv φ x * exp x)
    let r : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (deriv φ x * exp (-x))
    let f : ℝ → ℝ := fun x => ((1 / 2 : ℝ) * deriv (deriv φ) x + b x * deriv φ x) * p x
    have hd : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    have hl : ContDiff ℝ 1 l := contDiff_const.mul (hd.mul contDiff_exp)
    have hr : ContDiff ℝ 1 r := contDiff_const.mul (hd.mul (contDiff_exp.comp contDiff_id.neg))
    have cl : HasCompactSupport l := (hc.deriv.mul_right (f' := exp)).mul_left
    have cr : HasCompactSupport r := (hc.deriv.mul_right (f' := fun x => exp (-x))).mul_left
    have el : EqOn (deriv l) f (Iio 0) := by
      intro x hx
      have hh := ((hd.differentiable one_ne_zero x).hasDerivAt.mul (hasDerivAt_exp x)).const_mul (1 / 4 : ℝ)
      rw [show deriv l x = _ from hh.deriv]
      simp [f, p, b, mem_Iio.mp hx, abs_of_neg (mem_Iio.mp hx)]
      ring
    have er : EqOn (deriv r) f (Ioi 0) := by
      intro x hx
      have hh := ((hd.differentiable one_ne_zero x).hasDerivAt.mul ((hasDerivAt_id x).neg.exp)).const_mul (1 / 4 : ℝ)
      rw [show deriv r x = _ from hh.deriv]
      simp [f, p, b, not_lt.mpr (mem_Ioi.mp hx).le, ne_of_gt (mem_Ioi.mp hx), abs_of_pos (mem_Ioi.mp hx)]
      ring
    have il : IntegrableOn f (Iic 0) := (integrableOn_Iic_iff_integrableOn_Iio (f := f)).mpr
      ((hl.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport cl.deriv).integrableOn.congr_fun el measurableSet_Iio)
    have ir : IntegrableOn f (Ioi 0) :=
      (hr.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport cr.deriv).integrableOn.congr_fun er measurableSet_Ioi
    change ∫ x, f x = 0
    rw [← integral_Iic_add_Ioi il ir, integral_Iic_eq_integral_Iio,
      ← setIntegral_congr_fun measurableSet_Iio el, ← integral_Iic_eq_integral_Iio,
      ← setIntegral_congr_fun measurableSet_Ioi er, cl.integral_Iic_deriv_eq hl,
      cr.integral_Ioi_deriv_eq hr]
    simp [l, r]
