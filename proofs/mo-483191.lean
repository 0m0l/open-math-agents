import OMAStatements.S_mo_483191
import Mathlib

namespace OMA.W230_483191

open MeasureTheory Set Real
open scoped FourierTransform

lemma integrand_int (f : ℝ → ℝ) (hc : Continuous f) (hf : Integrable f) (t : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (↑(-2 * π * y * t) * Complex.I) • (f y : ℂ)) := by
  refine Integrable.mono' hf.norm (by fun_prop : Continuous fun y : ℝ =>
    Complex.exp (↑(-2 * π * y * t) * Complex.I) • (f y : ℂ)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

lemma re_eq (f : ℝ → ℝ) (hc : Continuous f) (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * π * y * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have := integral_re (𝕜 := ℂ) (integrand_int f hc hf t)
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  congr 1; funext y
  rw [smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Real.cos_neg]
  ring_nf

lemma im_eq (f : ℝ → ℝ) (hc : Continuous f) (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = ∫ y, -(f y * Real.sin (2 * π * y * t)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have := integral_im (𝕜 := ℂ) (integrand_int f hc hf t)
  simp only [RCLike.im_to_complex] at this
  rw [← this]
  congr 1; funext y
  rw [smul_eq_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Real.sin_neg]
  ring_nf

lemma inner_int (f : ℝ → ℝ) (x y : ℝ) :
    ∫ t in (0:ℝ)..x, f y * Real.cos (2 * π * y * t) = f y * OMA.S_mo_483191.sineKernel x y := by
  rw [intervalIntegral.integral_const_mul]
  congr 1
  unfold OMA.S_mo_483191.sineKernel
  split_ifs with hy
  · simp [hy]
  · have hc : 2 * π * y ≠ 0 := by positivity
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (fun t => Real.cos t) hc
    rw [this, integral_cos]
    simp [smul_eq_mul]
    field_simp

lemma sk_neg (x y : ℝ) : OMA.S_mo_483191.sineKernel (-x) y = - OMA.S_mo_483191.sineKernel x y := by
  unfold OMA.S_mo_483191.sineKernel
  split_ifs
  · rfl
  · rw [mul_neg, Real.sin_neg, neg_div]

lemma swap_int (f : ℝ → ℝ) (hc : Continuous f) (hf : Integrable f) (x : ℝ) :
    Integrable (Function.uncurry fun t y => f y * Real.cos (2 * π * y * t))
      ((volume.restrict (uIoc (0:ℝ) x)).prod volume) := by
  have hfin : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) x)) :=
    isFiniteMeasure_restrict.2 (by simp [uIoc, Real.volume_Ioc])
  have h1 : Integrable (fun p : ℝ × ℝ => (1:ℝ) * ‖f p.2‖)
      ((volume.restrict (uIoc (0:ℝ) x)).prod volume) :=
    (integrable_const (1:ℝ)).mul_prod hf.norm
  refine Integrable.mono' h1 (by fun_prop : Continuous fun p : ℝ × ℝ =>
    f p.2 * Real.cos (2 * π * p.2 * p.1)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  obtain ⟨t, y⟩ := p
  show ‖f y * Real.cos (2 * π * y * t)‖ ≤ 1 * ‖f y‖
  rw [norm_mul, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one (2 * π * y * t))

end OMA.W230_483191

open MeasureTheory Set Real OMA.W230_483191 in
open scoped FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f hev hc hf hFi
  have hφ : Integrable (fun y => (f y : ℂ)) := hf.ofReal
  have hcφ : Continuous (fun y => (f y : ℂ)) := by fun_prop
  set h : ℝ → ℝ := fun t => (𝓕 (fun y => (f y : ℂ)) t).re with hhdef
  have hh : Integrable h := hFi.re
  -- imaginary part vanishes
  have him : ∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
    intro t
    rw [im_eq f hc hf t]
    set k : ℝ → ℝ := fun y => -(f y * Real.sin (2 * π * y * t)) with hk
    have hodd : ∀ y, k (-y) = - k y := by
      intro y; simp only [hk]; rw [hev y]
      have : 2 * π * -y * t = -(2 * π * y * t) := by ring
      rw [this, Real.sin_neg]; ring
    have e : ∫ y, k (-y) = ∫ y, k y := integral_neg_eq_self k volume
    simp only [hodd, integral_neg] at e
    show ∫ y, k y = 0
    linarith
  refine ⟨him, ?_⟩
  -- total integral
  have htot : ∫ t, h t = f 0 := by
    have inv := hφ.fourierInv_fourier_eq hFi (hcφ.continuousAt) (v := 0)
    rw [Real.fourierInv_eq'] at inv
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at inv
    have := integral_re (𝕜 := ℂ) hFi
    simp only [RCLike.re_to_complex] at this
    rw [hhdef]; simp only
    rw [this, inv]; simp
  have heven : ∀ t, h (-t) = h t := by
    intro t
    simp only [hhdef]
    rw [re_eq f hc hf, re_eq f hc hf]
    congr 1; funext y
    rw [show 2 * π * y * -t = -(2 * π * y * t) by ring, Real.cos_neg]
  have hhalf : ∫ t in Iic 0, h t = f 0 / 2 := by
    have e1 := integral_comp_neg_Iic 0 h
    simp only [heven, neg_zero] at e1
    have e2 := intervalIntegral.integral_Iic_add_Ioi (b := 0) hh.integrableOn hh.integrableOn
    rw [htot, ← e1] at e2
    linarith
  set S : ℝ → ℝ := fun x => ∫ y, f y * OMA.S_mo_483191.sineKernel x y with hS
  have hF : ∀ x, ∫ t in Iic x, h t = f 0 / 2 + S x := by
    intro x
    have e := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) hh.integrableOn hh.integrableOn
    have e2 : ∫ t in (0:ℝ)..x, h t = S x := by
      have e3 : ∀ t, h t = ∫ y, f y * Real.cos (2 * π * y * t) := fun t => re_eq f hc hf t
      simp only [e3]
      rw [intervalIntegral_integral_swap (swap_int f hc hf x)]
      simp only [hS, inner_int]
    linarith
  have hSneg : ∀ x, S (-x) = - S x := by
    intro x; simp only [hS, sk_neg, mul_neg, integral_neg]
  constructor
  · intro H x hx
    have a1 := H x
    have a2 := H (-x)
    rw [hF] at a1 a2
    rw [hSneg] at a2
    show |S x| ≤ f 0 / 2
    rw [abs_le]; constructor <;> linarith
  · intro H x
    rw [hF]
    rcases le_total 0 x with hx | hx
    · have := abs_le.1 (show |S x| ≤ f 0 / 2 from H x hx)
      linarith
    · have := abs_le.1 (show |S (-x)| ≤ f 0 / 2 from H (-x) (by linarith))
      rw [hSneg] at this
      linarith

