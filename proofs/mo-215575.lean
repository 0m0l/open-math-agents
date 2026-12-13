import OMAStatements.S_mo_215575
import Mathlib

/-!
Chain rule: the real derivative of `f ∘ φ` at `z` is `L ∘ D` with `L = f'(φ z)`, `D = φ'(z)`.
Conformality gives `D I = I * d` with `d = D 1`. Writing `d = r + s I` and expanding the real-linear
map `L` on `d` and `I * d`, one finds `fz (f ∘ φ) z = fz f (φ z) * d` and
`fbarz (f ∘ φ) z = fbarz f (φ z) * star d`; the quotient gives the formula.
-/

open OMA.S_mo_215575 in
theorem OMA.solution : type_of% @OMA.S_mo_215575.main := by
  intro f φ z hf hφ hconf _ _
  have hL : ∀ (M : ℂ →L[ℝ] ℂ) (v : ℂ), M v = v.re * M 1 + v.im * M Complex.I := by
    intro M v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]
      exact (Complex.re_add_im v).symm
    calc M v = M (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg M hv
      _ = v.re * M 1 + v.im * M Complex.I := by
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hchain : fderiv ℝ (f ∘ φ) z = (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z hf hφ
  have hI : fderiv ℝ φ z Complex.I = Complex.I * fderiv ℝ φ z 1 := by
    have h := hconf 1
    rwa [mul_one] at h
  have hs : star (fderiv ℝ φ z 1) =
      ((fderiv ℝ φ z 1).re : ℂ) - (fderiv ℝ φ z 1).im * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hfz : fz (f ∘ φ) z = fz f (φ z) * fderiv ℝ φ z 1 := by
    unfold fz
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI,
      hL (fderiv ℝ f (φ z)) (fderiv ℝ φ z 1),
      hL (fderiv ℝ f (φ z)) (Complex.I * fderiv ℝ φ z 1), Complex.I_mul_re, Complex.I_mul_im]
    conv_rhs => rw [← Complex.re_add_im (fderiv ℝ φ z 1)]
    push_cast
    linear_combination
      (1 / 2 * ((fderiv ℝ φ z 1).im : ℂ) * fderiv ℝ f (φ z) Complex.I) * Complex.I_mul_I
  have hfb : fbarz (f ∘ φ) z = fbarz f (φ z) * star (fderiv ℝ φ z 1) := by
    unfold fbarz
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI,
      hL (fderiv ℝ f (φ z)) (fderiv ℝ φ z 1),
      hL (fderiv ℝ f (φ z)) (Complex.I * fderiv ℝ φ z 1), Complex.I_mul_re, Complex.I_mul_im, hs]
    push_cast
    linear_combination
      (1 / 2 * ((fderiv ℝ φ z 1).im : ℂ) * fderiv ℝ f (φ z) Complex.I) * Complex.I_mul_I
  unfold beltrami
  rw [hfz, hfb, div_mul_eq_mul_div, div_div]
