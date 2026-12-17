import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1
import Mathlib

-- Step InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1.R1.H2
-- Credit: @YevhenDiachenko0
-- Proof: write f as z^2 times the real function (sqrt 2 |z|)^(-1) and compute its real derivative;
-- with u = z/|z| one gets Df(a) = (2ua - u^2 <u,a>)/sqrt 2, and a direct computation using
-- |u| = 1 shows that Df preserves Im(conj a * b).

open Complex ContDiff

namespace OMA.P_InscribedSquareR1H1R1H1R1H2

lemma f_eq : (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) =
    (id * id * ⇑ofRealCLM ∘ (fun y : ℝ => y⁻¹) ∘ fun y : ℂ => Real.sqrt 2 * Real.sqrt (‖y‖ ^ 2)) := by
  funext z
  simp only [Pi.mul_apply, id, Function.comp_apply, ofRealCLM_apply]
  rw [Real.sqrt_sq (norm_nonneg z), div_eq_mul_inv, pow_two]
  push_cast
  ring

lemma f_eq' : (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) =
    fun z : ℂ => z ^ 2 * ofRealCLM ((Real.sqrt 2 * ‖z‖)⁻¹) := by
  funext z
  simp only [ofRealCLM_apply]
  rw [div_eq_mul_inv]
  push_cast
  ring

lemma fderiv_f (z : ℂ) (hz : z ≠ 0) (a : ℂ) :
    fderiv ℝ (fun z : ℂ => z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))) z a =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 * (z / (‖z‖ : ℂ)) * a - (z / (‖z‖ : ℂ)) ^ 2 *
        (((z / (‖z‖ : ℂ)).re * a.re + (z / (‖z‖ : ℂ)).im * a.im : ℝ) : ℂ)) := by
  have hn : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := (h1.sqrt hn).const_mul (Real.sqrt 2)
  have hc : Real.sqrt 2 * Real.sqrt (‖z‖ ^ 2) ≠ 0 := by positivity
  have h3 := (hasDerivAt_inv hc).comp_hasFDerivAt z h2
  have h4 := (ofRealCLM.hasFDerivAt).comp z h3
  have h5 := ((hasFDerivAt_id z).mul (hasFDerivAt_id z)).mul h4
  rw [f_eq, h5.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ofRealCLM_apply, Pi.mul_apply, id,
    Function.comp_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg z),
    Complex.inner, nsmul_eq_mul, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  have hr : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hr' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp
  ring

lemma key (u a b : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (k : ℝ) (hk : k ^ 2 = 1 / 2) :
    (starRingEnd ℂ ((k : ℂ) * (2 * u * a - u ^ 2 * ((u.re * a.re + u.im * a.im : ℝ) : ℂ))) *
      ((k : ℂ) * (2 * u * b - u ^ 2 * ((u.re * b.re + u.im * b.im : ℝ) : ℂ)))).im =
      (starRingEnd ℂ a * b).im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, pow_two, map_mul, map_sub]
  norm_num
  linear_combination
    ((4 * (u.re ^ 2 + u.im ^ 2) - 2 * (u.re ^ 2 + u.im ^ 2) ^ 2) * (a.re * b.im - a.im * b.re)) * hk +
    (-((u.re ^ 2 + u.im ^ 2) - 1) * (a.re * b.im - a.im * b.re)) * hu

theorem h2 : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2
  intro f z hz
  simp only [f]
  have hr : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  have hc : Real.sqrt 2 * ‖z‖ ≠ 0 := by positivity
  refine ⟨?_, fun a b => ?_⟩
  · rw [f_eq']
    exact (contDiffAt_id.pow 2).mul (ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).inv hc))
  · rw [fderiv_f z hz a, fderiv_f z hz b]
    apply key
    · rw [Complex.div_ofReal_re, Complex.div_ofReal_im, div_pow, div_pow, ← add_div,
        div_eq_one_iff_eq (pow_ne_zero 2 hr), Complex.sq_norm, Complex.normSq_apply]
      ring
    · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end OMA.P_InscribedSquareR1H1R1H1R1H2

theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 :=
  OMA.P_InscribedSquareR1H1R1H1R1H2.h2
