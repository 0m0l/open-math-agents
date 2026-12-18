import OMAReductions.R_mo_417861_R1
import Mathlib

/-!
# Proof of `mo-417861.R1.H1`

We prove the uniform mesh transition-density sensitivity estimate for the 1D Gaussian Euler
scheme (`OMA.R_mo_417861_R1.H1`, corresponding to Konakov--Kozhina--Menozzi Theorem 1.3)
via the discrete parametrix expansion with frozen-at-terminal-point Gaussian kernels and an
exponentially weighted discrete Gronwall induction.
-/

namespace OMA.P_mo_417861_R1_H1

open OMA.S_mo_417861 OMA.R_mo_417861_R1 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology BigOperators

noncomputable section

-- ### Section 1: 1D Gaussian Kernel, Convolution, and Variance Derivatives

private def gauss (v w : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))

private lemma gauss_pos {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 < gauss v w := by
  unfold gauss; positivity

private lemma gauss_nonneg {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 ≤ gauss v w :=
  (gauss_pos hv w).le

private lemma gauss_le_inv_sqrt {v : ℝ} (hv : 0 < v) (w : ℝ) :
    gauss v w ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  unfold gauss
  have hexp : Real.exp (-(w ^ 2) / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹)

private lemma gauss_mono_var {v1 v2 : ℝ} (hv1 : 0 < v1) (hle : v1 ≤ v2) (w : ℝ) :
    gauss v1 w ≤ Real.sqrt (v2 / v1) * gauss v2 w := by
  have hv2 : 0 < v2 := lt_of_lt_of_le hv1 hle
  unfold gauss
  have hsqrt : (Real.sqrt (2 * Real.pi * v1))⁻¹ =
      Real.sqrt (v2 / v1) * (Real.sqrt (2 * Real.pi * v2))⁻¹ := by
    rw [Real.sqrt_div hv2.le]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    rw [h1, h2]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    field_simp [hpi, hs1, hs2]
  have hexp : Real.exp (-(w ^ 2) / (2 * v1)) ≤ Real.exp (-(w ^ 2) / (2 * v2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v1))
      ≤ (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.sqrt (v2 / v1) * ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2))) := by
        rw [hsqrt]; ring

private lemma mul_abs_gauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |w| * gauss v w ≤ 2 * Real.sqrt v * gauss (2 * v) w := by
  unfold gauss
  set u : ℝ := |w| / Real.sqrt (2 * v) with hu_def
  have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg w) (Real.sqrt_nonneg _)
  have hw_eq : |w| = Real.sqrt (2 * v) * u := by
    rw [hu_def, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hu2 : u ^ 2 = w ^ 2 / (2 * v) := by
    rw [hu_def, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hexp_bound : u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    have h1 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      have := Real.add_one_le_exp (u ^ 2 / 2); linarith
    have h3 : u ≤ Real.exp (u ^ 2 / 2) := le_trans h1 h2
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(u ^ 2 / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hu2]; ring
  have hsqrt_rel : Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹ =
      2 * Real.sqrt v * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    have h1 : Real.sqrt (2 * v) = Real.sqrt 2 * Real.sqrt v := Real.sqrt_mul (by norm_num) v
    have h2 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
      Real.sqrt_mul (by positivity) v
    have h3 : Real.sqrt (2 * Real.pi * (2 * v)) = Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * Real.sqrt v) := by
      rw [show 2 * Real.pi * (2 * v) = (2 * Real.pi) * (2 * v) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), h1]
    rw [h1, h2, h3]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2n : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hvn : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi, h2n, hvn]
    rw [hsq2]
  calc |w| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      = (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (u * Real.exp (-(u ^ 2 / 2))) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        rw [hw_eq, hexp_split]; ring
    _ ≤ (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) * 1 *
          Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        gcongr
    _ = 2 * Real.sqrt v * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hsqrt_rel]; ring

private lemma gauss_eq_gaussianPDFReal {μ v : ℝ} (hv : 0 < v) (y : ℝ) :
    gauss v (y - μ) = gaussianPDFReal μ v.toNNReal y := by
  rw [gauss, gaussianPDFReal_def, Real.coe_toNNReal v hv.le]

private lemma integrable_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun y : ℝ => gauss v (y - x)) := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * v))).comp_sub_right x).const_mul _

private lemma integral_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y : ℝ, gauss v (y - x)) = 1 := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2)) x,
    integral_gaussian]
  have hdiv : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by field_simp [hv.ne']
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integral_gaussianReal_eq {x v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ y : ℝ, f y ∂gaussianReal x v.toNNReal) = ∫ y : ℝ, gauss v (y - x) * f y := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal v hv.le] at this
    exact hv.ne' this
  rw [gaussianReal_of_var_ne_zero x hv_ne]
  have hmeas : Measurable (gaussianPDF x v.toNNReal) := by
    rw [gaussianPDF_def]
    exact ENNReal.measurable_ofReal.comp (by
      rw [gaussianPDFReal_def]; fun_prop)
  have hlt : ∀ᵐ y ∂volume, gaussianPDF x v.toNNReal y < ⊤ :=
    ae_of_all _ fun y => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [← gauss_eq_gaussianPDFReal hv y,
    ENNReal.toReal_ofReal (gauss_nonneg hv _), smul_eq_mul]

private lemma gauss_conv {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (x y : ℝ) :
    (∫ z : ℝ, gauss v1 (z - x) * gauss v2 (y - z)) = gauss (v1 + v2) (y - x) := by
  have hv12 : 0 < v1 + v2 := by linarith
  let b : ℝ := (v1 + v2) / (2 * v1 * v2)
  let c : ℝ := (v2 * x + v1 * y) / (v1 + v2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : ∀ z : ℝ, -(z - x) ^ 2 / (2 * v1) + -(y - z) ^ 2 / (2 * v2) =
      -((y - x) ^ 2) / (2 * (v1 + v2)) + (-b * (z - c) ^ 2) := by
    intro z
    dsimp only [b, c]
    field_simp [hv1.ne', hv2.ne', hv12.ne']
    ring
  have hrew : (fun z : ℝ => gauss v1 (z - x) * gauss v2 (y - z)) =
      fun z => ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
    funext z
    unfold gauss
    calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-((z - x) ^ 2) / (2 * v1)) *
            ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-((y - z) ^ 2) / (2 * v2)))
        = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            (Real.exp (-((z - x) ^ 2) / (2 * v1)) * Real.exp (-((y - z) ^ 2) / (2 * v2))) := by ring
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((z - x) ^ 2) / (2 * v1) + -((y - z) ^ 2) / (2 * v2)) := by rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)) + -b * (z - c) ^ 2) := by rw [hsq z]
      _ = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
          rw [Real.exp_add]; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun z : ℝ => Real.exp (-b * z ^ 2)) c,
    integral_gaussian]
  unfold gauss
  have hconst : (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
      Real.sqrt (Real.pi / b) = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ := by
    have hpb : Real.pi / b = 2 * Real.pi * v1 * v2 / (v1 + v2) := by
      dsimp [b]; field_simp [hv1.ne', hv2.ne', hv12.ne']
    rw [hpb, Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    have h3 : Real.sqrt (2 * Real.pi * (v1 + v2)) = Real.sqrt (2 * Real.pi) * Real.sqrt (v1 + v2) :=
      Real.sqrt_mul (by positivity) (v1 + v2)
    have h4 : Real.sqrt (2 * Real.pi * v1 * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 * Real.sqrt v2 := by
      rw [Real.sqrt_mul (by positivity) v2, Real.sqrt_mul (by positivity) v1]
    rw [h1, h2, h3, h4]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    have hs12 : Real.sqrt (v1 + v2) ≠ 0 := (Real.sqrt_pos.mpr hv12).ne'
    field_simp [hpi, hs1, hs2, hs12]
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) * Real.sqrt (Real.pi / b)
      = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.sqrt (Real.pi / b)) * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by
        rw [hconst]

private def dgauss (v w : ℝ) : ℝ :=
  ((w ^ 2 - v) / (2 * v ^ 2)) * gauss v w

private def ddgauss (v w : ℝ) : ℝ :=
  (((w ^ 2 / (2 * v)) ^ 2 - 3 * (w ^ 2 / (2 * v)) + 3 / 4) / v ^ 2) * gauss v w

private lemma hasDerivAt_gauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => gauss t w) (dgauss v w) v := by
  have h2piv : 0 < 2 * Real.pi * v := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) / (Real.sqrt (2 * Real.pi * v)) ^ 2) v := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) v :=
      ((hasDerivAt_id v).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t))
        ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) v :=
      hlin.sqrt h2piv.ne'
    exact hsq.inv (Real.sqrt_pos.mpr h2piv).ne'
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(w ^ 2) / (2 * t)))
      (Real.exp (-(w ^ 2) / (2 * v)) * (w ^ 2 / (2 * v ^ 2))) v := by
    have hdiv : HasDerivAt (fun t : ℝ => -(w ^ 2) / (2 * t)) (w ^ 2 / (2 * v ^ 2)) v := by
      have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 v :=
        ((hasDerivAt_id v).const_mul 2).congr_deriv (mul_one _)
      have hq := (hasDerivAt_const v (-(w ^ 2))).div hden (by positivity : 2 * v ≠ 0)
      exact hq.congr_deriv (by field_simp [hv.ne']; ring)
    exact hdiv.exp
  have hprod : HasDerivAt (fun t : ℝ => gauss t w) _ v := h1.mul h2
  refine hprod.congr_deriv ?_
  unfold dgauss gauss
  have hsq_sq : (Real.sqrt (2 * Real.pi * v)) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2piv.le
  have hs_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr h2piv).ne'
  rw [hsq_sq]
  field_simp [hv.ne', Real.pi_pos.ne', hs_ne]
  ring

private lemma hasDerivAt_dgauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => dgauss t w) (ddgauss v w) v := by
  have hcoef : HasDerivAt (fun t : ℝ => (w ^ 2 - t) / (2 * t ^ 2))
      (((-1) * (2 * v ^ 2) - (w ^ 2 - v) * (4 * v)) / (2 * v ^ 2) ^ 2) v := by
    have hnum : HasDerivAt (fun t : ℝ => w ^ 2 - t) (-1) v :=
      ((hasDerivAt_const v (w ^ 2)).sub (hasDerivAt_id v)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * v) v :=
      ((hasDerivAt_pow 2 v).const_mul 2).congr_deriv (by norm_num; ring)
    exact hnum.div hden (by positivity : 2 * v ^ 2 ≠ 0)
  have hprod : HasDerivAt (fun t : ℝ => dgauss t w) _ v := hcoef.mul (hasDerivAt_gauss hv w)
  refine hprod.congr_deriv ?_
  unfold ddgauss dgauss
  field_simp [hv.ne']
  ring

private lemma abs_dgauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |dgauss v w| ≤ (3 / v) * gauss (2 * v) w := by
  unfold dgauss gauss
  set s : ℝ := w ^ 2 / (2 * v) with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hcoef : |(w ^ 2 - v) / (2 * v ^ 2)| ≤ (s + 1 / 2) / v := by
    rw [show (w ^ 2 - v) / (2 * v ^ 2) = (s - 1 / 2) / v by rw [hs_def]; field_simp [hv.ne']]
    rw [abs_div, abs_of_pos hv]
    gcongr
    calc |s - 1 / 2| ≤ |s| + |1 / 2| := abs_sub s (1 / 2)
      _ = s + 1 / 2 := by rw [abs_of_nonneg hs_nn, abs_of_nonneg (by norm_num)]
  have hexp_bound : (s + 1 / 2) * Real.exp (-(s / 2)) ≤ 2 := by
    have h1 : s + 1 / 2 ≤ 2 * (1 + s / 2) := by linarith
    have h2 : 1 + s / 2 ≤ Real.exp (s / 2) := by
      have := Real.add_one_le_exp (s / 2); linarith
    have h3 : s + 1 / 2 ≤ 2 * Real.exp (s / 2) := le_trans h1 (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(s / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hs_def]; ring
  have hsqrt_rel : (Real.sqrt (2 * Real.pi * v))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi * v)]
    have h1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h1, h2]
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  calc |(w ^ 2 - v) / (2 * v ^ 2)| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      ≤ ((s + 1 / 2) / v) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))) := by
        gcongr
    _ = ((s + 1 / 2) * Real.exp (-(s / 2))) * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hexp_split, hsqrt_rel]; ring
    _ ≤ 2 * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr
    _ = (2 * Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by ring
    _ ≤ (3 / v) * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr

private lemma abs_ddgauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |ddgauss v w| ≤ (12 / v ^ 2) * gauss (2 * v) w := by
  unfold ddgauss gauss
  set s : ℝ := w ^ 2 / (2 * v) with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hpoly : |s ^ 2 - 3 * s + 3 / 4| ≤ s ^ 2 + 3 * s + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hexp_bound : (s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2)) ≤ 8 := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ s / 2 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    have h1 : s ^ 2 + 3 * s + 1 ≤ 8 * (1 + s / 2 + (s / 2) ^ 2 / 2) := by nlinarith
    have h2 : s ^ 2 + 3 * s + 1 ≤ 8 * Real.exp (s / 2) := le_trans h1 (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h2
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(s / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hs_def]; ring
  have hsqrt_rel : (Real.sqrt (2 * Real.pi * v))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi * v)]
    have h1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h1, h2]
  have h8sqrt2 : 8 * Real.sqrt 2 ≤ 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [abs_mul, abs_div, abs_of_pos (pow_pos hv 2), abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), abs_of_pos (Real.exp_pos _)]
  calc |s ^ 2 - 3 * s + 3 / 4| / v ^ 2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      ≤ ((s ^ 2 + 3 * s + 1) / v ^ 2) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))) := by
        gcongr
    _ = ((s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2))) * (Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hexp_split, hsqrt_rel]; ring
    _ ≤ 8 * (Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr
    _ = (8 * Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by ring
    _ ≤ (12 / v ^ 2) * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr

private lemma abs_gauss_sub_le {v1 v2 a b : ℝ} (ha : 0 < a)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) (w : ℝ) :
    |gauss v1 w - gauss v2 w| ≤
      ((3 / a) * Real.sqrt (b / a) * gauss (2 * b) w) * |v1 - v2| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => gauss s w) (dgauss t w) (Icc a b) t :=
    fun t ht => (hasDerivAt_gauss (lt_of_lt_of_le ha ht.1) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖dgauss t w‖ ≤ (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |dgauss t w|
        ≤ (3 / t) * gauss (2 * t) w := abs_dgauss_le ht_pos w
      _ ≤ (3 / a) * (Real.sqrt ((2 * b) / (2 * t)) * gauss (2 * b) w) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha ht.1)
            (gauss_mono_var (by positivity) (by linarith [ht.2]) w)
            (gauss_nonneg (by positivity) w) (by positivity)
      _ ≤ (3 / a) * (Real.sqrt (b / a) * gauss (2 * b) w) := by
          have hdiv : (2 * b) / (2 * t) = b / t := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left (le_trans ha.le (le_trans ht.1 ht.2)) ha ht.1
          have hsqrt : Real.sqrt (b / t) ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hbt
          have hg : 0 ≤ gauss (2 * b) w := gauss_nonneg (by linarith [ht.1, ht.2]) w
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hg) (by positivity)
      _ = (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by ring
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b) hv2 hv1

private lemma abs_dgauss_sub_le {v1 v2 a b : ℝ} (ha : 0 < a)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) (w : ℝ) :
    |dgauss v1 w - dgauss v2 w| ≤
      ((12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w) * |v1 - v2| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => dgauss s w) (ddgauss t w) (Icc a b) t :=
    fun t ht => (hasDerivAt_dgauss (lt_of_lt_of_le ha ht.1) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖ddgauss t w‖ ≤ (12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |ddgauss t w|
        ≤ (12 / t ^ 2) * gauss (2 * t) w := abs_ddgauss_le ht_pos w
      _ ≤ (12 / a ^ 2) * (Real.sqrt ((2 * b) / (2 * t)) * gauss (2 * b) w) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 2)
              (pow_le_pow_left₀ ha.le ht.1 2))
            (gauss_mono_var (by positivity) (by linarith [ht.2]) w)
            (gauss_nonneg (by positivity) w) (by positivity)
      _ ≤ (12 / a ^ 2) * (Real.sqrt (b / a) * gauss (2 * b) w) := by
          have hdiv : (2 * b) / (2 * t) = b / t := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left (le_trans ha.le (le_trans ht.1 ht.2)) ha ht.1
          have hsqrt : Real.sqrt (b / t) ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hbt
          have hg : 0 ≤ gauss (2 * b) w := gauss_nonneg (by linarith [ht.1, ht.2]) w
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hg) (by positivity)
      _ = (12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w := by ring
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b) hv2 hv1

private lemma gauss_sub_eq_integral {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (w : ℝ) :
    gauss v1 w - gauss v2 w =
      ∫ θ in (0 : ℝ)..1, (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w := by
  have hpos : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, 0 < v2 + θ * (v1 - v2) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    by_cases h12 : v1 ≤ v2 <;> nlinarith [hθ.1, hθ.2]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => gauss (v2 + s * (v1 - v2)) w)
        ((v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) θ := by
    intro θ hθ
    have hlin : HasDerivAt (fun s : ℝ => v2 + s * (v1 - v2)) (v1 - v2) θ :=
      ((hasDerivAt_const θ v2).add ((hasDerivAt_id θ).mul_const (v1 - v2))).congr_deriv (by ring)
    exact ((hasDerivAt_gauss (hpos θ hθ) w).comp θ hlin).congr_deriv (mul_comm _ _)
  have hcont : ContinuousOn (fun θ : ℝ => (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) (Set.uIcc 0 1) := by
    intro θ hθ
    have hp := hpos θ hθ
    have hlin : ContinuousAt (fun s : ℝ => v2 + s * (v1 - v2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t w) (v2 + θ * (v1 - v2)) :=
      (hasDerivAt_dgauss hp w).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (v2 + s * (v1 - v2)) w) θ :=
      ContinuousAt.comp (f := fun s : ℝ => v2 + s * (v1 - v2)) (g := fun t : ℝ => dgauss t w) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simpa using hint.symm

-- ### Section 2: Elementary Exponentially-Weighted Finite Sum Bound

private lemma sum_exp_neg_div_sqrt_le {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) (K : ℕ) :
    (∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      3 / Real.sqrt lam := by
  let R0 : ℕ := Nat.floor (1 / (lam * h))
  let M1 : ℕ := min K R0
  have hsplit : ∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) =
      (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) +
      (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) := by
    have hdisj : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) K) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 K = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hpart1 : (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      2 / Real.sqrt lam := by
    have hterm : ∀ r ∈ Finset.Icc 1 M1,
        Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
          2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp1 : Real.exp (-(lam * (r : ℝ) * h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh]
      have hsq_diff : Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
        have hpos_sum : 0 < Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _)
        rw [eq_div_iff hpos_sum.ne']
        have h1 : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
        have h2 : Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 = ((r - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have h3 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        nlinarith
      have hden_le : Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
        have : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
        linarith
      have hinv : 1 / (2 * Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) := by
        rw [hsq_diff]
        exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _))
          hden_le
      have hrewrite : h / Real.sqrt ((r : ℝ) * h) = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by
        rw [Real.sqrt_mul hr_pos.le]
        have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
        have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
        field_simp [hsh, hsr]
        linarith
      calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
          ≤ 1 * (h / Real.sqrt ((r : ℝ) * h)) := by gcongr
        _ = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by rw [one_mul, hrewrite]
        _ ≤ 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by gcongr
    have htele : (∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ))) =
        Real.sqrt (M1 : ℝ) := by
      have hbij : ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range M1, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [Finset.mem_Icc] at hr
          rw [show r - 1 + 1 = r by omega]
      rw [hbij, Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ))]
      simp
    calc (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
        ≤ ∑ r ∈ Finset.Icc 1 M1, 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.sqrt h * ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.sqrt h * Real.sqrt (M1 : ℝ) := by rw [htele]
      _ = 2 * Real.sqrt ((M1 : ℝ) * h) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      _ ≤ 2 * Real.sqrt (1 / lam) := by
          gcongr
          have hM1 : (M1 : ℝ) ≤ (R0 : ℝ) := Nat.cast_le.mpr (min_le_right K R0)
          have hR0 : (R0 : ℝ) ≤ 1 / (lam * h) := Nat.floor_le (by positivity)
          have h1 : (M1 : ℝ) * h ≤ (1 / (lam * h)) * h := mul_le_mul_of_nonneg_right (le_trans hM1 hR0) hh.le
          rwa [show (1 / (lam * h)) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at h1
      _ = 2 / Real.sqrt lam := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  have hpart2 : (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      1 / Real.sqrt lam := by
    by_cases hKM : K ≤ M1
    · have hemp : Finset.Icc (M1 + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · have hM1_eq : M1 = R0 := min_eq_right (by omega)
      have hterm : ∀ r ∈ Finset.Icc (M1 + 1) K,
          Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
            (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
        intro r hr
        have hr1 : M1 + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_gt : 1 / (lam * h) < (r : ℝ) := by
          have hfl := Nat.lt_floor_add_one (1 / (lam * h))
          have hr_ge : (R0 + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : R0 + 1 ≤ r)
          linarith
        have hrh_gt : 1 / lam < (r : ℝ) * h := by
          have := mul_lt_mul_of_pos_right hr_gt hh
          rwa [show 1 / (lam * h) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at this
        have hinv_sqrt : 1 / Real.sqrt ((r : ℝ) * h) ≤ Real.sqrt lam := by
          have h1 : Real.sqrt (1 / lam) ≤ Real.sqrt ((r : ℝ) * h) := Real.sqrt_le_sqrt hrh_gt.le
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
          have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1 / Real.sqrt lam) h1
          simpa using h2
        have hexp_diff : Real.exp (-(lam * (r : ℝ) * h)) * (lam * h) ≤
            Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
          have hadd := Real.add_one_le_exp (lam * h)
          have hmul := mul_le_mul_of_nonneg_left (show lam * h ≤ Real.exp (lam * h) - 1 by linarith)
            (Real.exp_pos (-(lam * (r : ℝ) * h))).le
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          have hprod : Real.exp (-(lam * (r : ℝ) * h)) * (Real.exp (lam * h) - 1) =
              Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, hcast]; congr 2; ring
          rwa [hprod] at hmul
        have hsqrt_lam : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
          have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
          have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          field_simp [hs, hlam.ne']; linarith
        calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
            = Real.exp (-(lam * (r : ℝ) * h)) * h * (1 / Real.sqrt ((r : ℝ) * h)) := by ring
          _ ≤ Real.exp (-(lam * (r : ℝ) * h)) * h * Real.sqrt lam := by gcongr
          _ = (Real.sqrt lam / lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by
              field_simp [hlam.ne']
          _ = (1 / Real.sqrt lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by rw [hsqrt_lam]
          _ ≤ (1 / Real.sqrt lam) *
                (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
              gcongr
      have htele : (∑ r ∈ Finset.Icc (M1 + 1) K,
            (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)))) =
          Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h)) := by
        let g : ℕ → ℝ := fun k => -Real.exp (-(lam * ((M1 + k : ℕ) : ℝ) * h))
        have hbij : ∑ r ∈ Finset.Icc (M1 + 1) K,
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) =
            ∑ k ∈ Finset.range (K - M1), (g (k + 1) - g k) := by
          refine Finset.sum_bij (fun r _ => r - (M1 + 1)) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
          · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨M1 + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            dsimp only [g]
            have h1 : M1 + (r - (M1 + 1) + 1) = r := by omega
            have h2 : M1 + (r - (M1 + 1)) = r - 1 := by omega
            rw [h1, h2]; ring
        rw [hbij, Finset.sum_range_sub g]
        dsimp only [g]
        have h1 : M1 + (K - M1) = K := by omega
        rw [h1, add_zero]; ring
      calc (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
          ≤ ∑ r ∈ Finset.Icc (M1 + 1) K, (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) :=
            Finset.sum_le_sum hterm
        _ = (1 / Real.sqrt lam) *
              (Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h))) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ (1 / Real.sqrt lam) * 1 := by
            gcongr
            have h1 : Real.exp (-(lam * (M1 : ℝ) * h)) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh, Nat.cast_nonneg (α := ℝ) M1]
            have h2 : 0 < Real.exp (-(lam * (K : ℝ) * h)) := Real.exp_pos _
            linarith
        _ = 1 / Real.sqrt lam := mul_one _
  have hsum3 : 2 / Real.sqrt lam + 1 / Real.sqrt lam = 3 / Real.sqrt lam := by ring
  linarith

-- ### Section 3: Exact Discrete Transition Density and Chapman--Kolmogorov Identity

private def stepVar (a : Coeff) (h : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  h * (a ((j : ℝ) * h) x) ^ 2

private def stepDens (a : Coeff) (h : ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  gauss (stepVar a h j x) (y - x)

private def transDens (a : Coeff) (h : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, j, x, y => stepDens a h j x y
  | k + 1, j, x, y => ∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y

private lemma stepVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    h ≤ stepVar a h j x ∧ stepVar a h j x ≤ M ^ 2 * h := by
  have hmem : (j : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hj⟩
  have ⟨hlo, hhi⟩ := (ha.2 _ hmem).1 x
  unfold stepVar
  have ha1 : 1 ≤ (a ((j : ℝ) * h) x) ^ 2 := by nlinarith
  have haM : (a ((j : ℝ) * h) x) ^ 2 ≤ M ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma stepVar_pos {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) : 0 < stepVar a h j x :=
  lt_of_lt_of_le hh (stepVar_bounds ha hh hj x).1

private lemma stepDens_nonneg {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) : 0 ≤ stepDens a h j x y :=
  gauss_nonneg (stepVar_pos ha hh hj x) (y - x)

private lemma stepDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
  have hlo := (stepVar_bounds ha hh hj x).1
  calc stepDens a h j x y
      ≤ (Real.sqrt (2 * Real.pi * stepVar a h j x))⁻¹ := gauss_le_inv_sqrt (lt_of_lt_of_le hh hlo) _
    _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
        gcongr

private lemma continuous_stepDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) :
    Continuous (fun p : ℝ × ℝ => stepDens a h j p.1 p.2) := by
  have ha_cont : Continuous (fun x : ℝ => a ((j : ℝ) * h) x) :=
    ha.1.comp (continuous_const.prodMk continuous_id)
  have hvar_cont : Continuous (fun x : ℝ => stepVar a h j x) := by
    unfold stepVar; fun_prop
  have hvar_pos : ∀ x : ℝ, 0 < stepVar a h j x := stepVar_pos ha hh hj
  unfold stepDens gauss
  have h1 : Continuous (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * stepVar a h j p.1))⁻¹) :=
    (Continuous.sqrt (continuous_const.mul (hvar_cont.comp continuous_fst))).inv₀
      (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hvar_pos p.1))).ne')
  have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.2 - p.1) ^ 2) / (2 * stepVar a h j p.1))) :=
    Real.continuous_exp.comp
      ((((continuous_snd.sub continuous_fst).pow 2).neg).div
        (continuous_const.mul (hvar_cont.comp continuous_fst))
        (fun p => (mul_pos (by norm_num) (hvar_pos p.1)).ne'))
  exact h1.mul h2

private lemma integrable_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    Integrable (fun y : ℝ => stepDens a h j x y) :=
  integrable_gauss (stepVar_pos ha hh hj x) x

private lemma integral_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    (∫ y : ℝ, stepDens a h j x y) = 1 :=
  integral_gauss (stepVar_pos ha hh hj x) x

private lemma stepDens_le_gauss_max {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ M * gauss (M ^ 2 * h) (y - x) := by
  have ⟨hlo, hhi⟩ := stepVar_bounds ha hh hj x
  calc stepDens a h j x y
      ≤ Real.sqrt ((M ^ 2 * h) / stepVar a h j x) * gauss (M ^ 2 * h) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hh hlo) hhi (y - x)
    _ ≤ M * gauss (M ^ 2 * h) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (M ^ 2 * h) / stepVar a h j x ≤ M ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hh hlo)]
          nlinarith
        calc Real.sqrt ((M ^ 2 * h) / stepVar a h j x)
            ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
          _ = M := Real.sqrt_sq (by linarith)

private lemma transDens_props {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T →
      (∀ x y, 0 ≤ transDens a h k j x y) ∧
      (∀ x y, transDens a h k j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹) ∧
      StronglyMeasurable (fun p : ℝ × ℝ => transDens a h k j p.1 p.2) ∧
      (∀ x, Integrable (fun y : ℝ => transDens a h k j x y)) ∧
      (∀ x, (∫ y : ℝ, transDens a h k j x y) = 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    refine ⟨stepDens_nonneg ha hh hj', stepDens_le ha hh hj',
      (continuous_stepDens ha hh hj').stronglyMeasurable,
      integrable_stepDens_right ha hh hj', integral_stepDens_right ha hh hj'⟩
  | succ k ih =>
    intro j hj
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, hone⟩ := ih (j + 1) hjk
    have hnn' : ∀ x y, 0 ≤ transDens a h (k + 1) j x y := fun x y => by
      unfold transDens
      exact integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y)
    have hle' : ∀ x y, transDens a h (k + 1) j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := fun x y => by
      unfold transDens
      have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
          exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
      calc (∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y)
          ≤ ∫ z : ℝ, stepDens a h j x z * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            integral_mono hint_z ((integrable_stepDens_right ha hh hj0 x).mul_const _)
              fun z => mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        _ = (∫ z : ℝ, stepDens a h j x z) * (Real.sqrt (2 * Real.pi * h))⁻¹ := integral_mul_const _ _
        _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by rw [integral_stepDens_right ha hh hj0 x, one_mul]
    have hsm' : StronglyMeasurable (fun p : ℝ × ℝ => transDens a h (k + 1) j p.1 p.2) := by
      have hjoint : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
          stepDens a h j q.1.1 q.2 * transDens a h k (j + 1) q.2 q.1.2) :=
        ((continuous_stepDens ha hh hj0).stronglyMeasurable.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hsm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact hjoint.integral_prod_right
    have hlint : ∀ x, ∫⁻ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) = 1 := by
      intro x
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      have hinner : ∀ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner]
      rw [lintegral_lintegral_swap (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable]
      have hstep_y : ∀ z : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y)) =
          ENNReal.ofReal (stepDens a h j x z) := by
        intro z
        simp_rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)]
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
          (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint z) (ae_of_all _ fun y => hnn z y),
          hone z, ENNReal.ofReal_one, mul_one]
      simp_rw [hstep_y]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stepDens_right ha hh hj0 x)
        (ae_of_all _ fun z => stepDens_nonneg ha hh hj0 x z),
        integral_stepDens_right ha hh hj0 x, ENNReal.ofReal_one]
    have hint' : ∀ x, Integrable (fun y : ℝ => transDens a h (k + 1) j x y) := fun x => by
      refine ⟨(hsm'.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hnn' x y), hlint x]
      exact ENNReal.one_lt_top
    have hone' : ∀ x, (∫ y : ℝ, transDens a h (k + 1) j x y) = 1 := fun x => by
      have h1 := ofReal_integral_eq_lintegral_ofReal (hint' x) (ae_of_all _ fun y => hnn' x y)
      rw [hlint x, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hnn' x)) zero_le_one).mp h1
    exact ⟨hnn', hle', hsm', hint', hone'⟩

private lemma backward_eq_setIntegral_transDens {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T → ∀ x : ℝ,
      backward a h (k + 1) j x = ∫ y in Ioi (0 : ℝ), transDens a h k j x y := by
  intro k
  induction k with
  | zero =>
    intro j hj x
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    simp only [backward, transDens]
    have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj' x
    rw [integral_gaussianReal_eq hvar]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : 0 < y <;> simp [Set.indicator, hy, stepDens, stepVar]
  | succ k ih =>
    intro j hj x
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, _⟩ := transDens_props ha hh k (j + 1) hjk
    obtain ⟨hnn', _, _, hint', _⟩ := transDens_props ha hh (k + 1) j hj
    have hlhs : backward a h (k + 2) j x =
        ∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) := by
      change (∫ z : ℝ, backward a h (k + 1) (j + 1) z ∂gaussianReal x (h * (a ((j : ℝ) * h) x) ^ 2).toNNReal) = _
      have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj0 x
      rw [integral_gaussianReal_eq hvar]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ih (j + 1) hjk z]; rfl
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
        ENNReal.ofReal (∫ y in Ioi (0 : ℝ), transDens a h (k + 1) j x y) := by
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) := by
        refine (integrable_stepDens_right ha hh hj0 x).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ => ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) :=
            hsm.integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y :=
            setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y
          have h2 : (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) ≤ 1 := by
            calc (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)
                ≤ ∫ y : ℝ, transDens a h k (j + 1) z y :=
                  setIntegral_le_integral (hint z) (ae_of_all _ fun y => hnn z y)
              _ = 1 := (transDens_props ha hh k (j + 1) hjk).2.2.2.2 z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          simpa using mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y)),
          ofReal_integral_eq_lintegral_ofReal (hint' x).integrableOn
            (ae_of_all _ fun y => hnn' x y)]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
          ∫⁻ y : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint z).integrableOn (ae_of_all _ fun y => hnn z y),
          ← lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
            (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        refine lintegral_congr fun y => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ y : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      exact (lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
        (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y))
      (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn' x y)).mp h_eq_ofReal

private lemma transDens_step_right {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h (k + 1) j x y =
        ∫ u : ℝ, transDens a h k j x u * stepDens a h (j + k + 1) u y := by
  intro k
  induction k with
  | zero =>
    intro j _ x y
    unfold transDens; rfl
  | succ k ih =>
    intro j hj x y
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + (k + 1) + 1)
      nlinarith
    have hjk1 : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rwa [this]
    have hjk0 : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (((j + 1) + k : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hlast : ((j + (k + 1) + 1 : ℕ) : ℝ) * h ≤ T := hj
    have hlast' : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := hjk1
    have hjk_a : ((j + (k + 1) : ℕ) : ℝ) * h ≤ T := by
      have : ((j + (k + 1) : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    obtain ⟨hnn1, hle1, hsm1, hint1, _⟩ := transDens_props ha hh k (j + 1) hjk0
    obtain ⟨hnn2, hle2, hsm2, hint2, _⟩ := transDens_props ha hh (k + 1) j hjk_a
    have hlhs : transDens a h (k + 2) j x y =
        ∫ z : ℝ, stepDens a h j x z * (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
      change (∫ z : ℝ, stepDens a h j x z * transDens a h (k + 1) (j + 1) z y) = _
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have hidx : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rw [ih (j + 1) hjk1 z y, hidx]
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
        ENNReal.ofReal (∫ u : ℝ, transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
      have hint_u : ∀ z : ℝ, Integrable (fun u : ℝ => transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
        intro z
        refine ((hint1 z).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm1.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ =>
              ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) :=
            (hsm1.mul ((continuous_stepDens ha hh hlast).stronglyMeasurable.comp_measurable
              (measurable_snd.prodMk measurable_const))).integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y :=
            integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)
          have h2 : (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := by
            calc _ ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  integral_mono (hint_u z) ((hint1 z).mul_const _)
                    fun u => mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
              _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by
                  rw [integral_mul_const, (transDens_props ha hh k (j + 1) hjk0).2.2.2.2 z, one_mul]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          exact mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      have hint_rhs : Integrable (fun u : ℝ => transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
        refine ((hint2 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm2.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn2 x u)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))),
          ofReal_integral_eq_lintegral_ofReal hint_rhs
            (ae_of_all _ fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
          ∫⁻ u : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint_u z)
            (ae_of_all _ fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)),
          ← lintegral_const_mul (f := fun u => ENNReal.ofReal (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) _
            (ENNReal.measurable_ofReal.comp
              ((hsm1.measurable.comp (measurable_const.prodMk measurable_id)).mul
                (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable)))]
        refine lintegral_congr fun u => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ u : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro u
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z u) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm1.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u))]
            exact mul_le_mul_of_nonneg_left (hle1 z u) (stepDens_nonneg ha hh hj0 x z)
        simp only [transDens]
        rw [ENNReal.ofReal_mul (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ofReal_integral_eq_lintegral_ofReal hint_z
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ← lintegral_mul_const (f := fun z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z u)) _
            (ENNReal.measurable_ofReal.comp
              ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable).mul
                (hsm1.measurable.comp (measurable_id.prodMk measurable_const))))]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)), mul_assoc]
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * (transDens a h k (j + 1) p.1 p.2 * stepDens a h (j + (k + 1) + 1) p.2 y))) :=
        ENNReal.measurable_ofReal.comp
          (((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst)).mul
            (hsm1.measurable.mul
              (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable.comp
                measurable_snd)))
      exact (lintegral_lintegral_swap
        (f := fun u z => ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)))
      (integral_nonneg fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))).mp h_eq_ofReal

-- ### Section 4: Frozen Kernel, Parametrix Kernel, and Exact Telescoping Identity

private def frozenVar (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y

private def frozenDens (a : Coeff) (h : ℝ) (k j : ℕ) (x y : ℝ) : ℝ :=
  gauss (frozenVar a h k j y) (y - x)

private def paramVar (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  stepVar a h m u + ∑ r ∈ Finset.range k, stepVar a h (m + 1 + r) y

private def paramKernel (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  gauss (paramVar a h k m u y) (y - u) - frozenDens a h k m u y

private lemma frozenVar_succ (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) :
    frozenVar a h (k + 1) j y = stepVar a h j y + frozenVar a h k (j + 1) y := by
  unfold frozenVar
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have : j + (r + 1) = j + 1 + r := by omega
  rw [this]

private lemma paramVar_succ (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) :
    paramVar a h (k + 1) m u y = stepVar a h m u + frozenVar a h k (m + 1) y := by
  rfl

private lemma paramVar_zero (a : Coeff) (h : ℝ) (m : ℕ) (u y : ℝ) :
    paramVar a h 0 m u y = stepVar a h m u := by
  unfold paramVar; simp

private lemma frozenVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ frozenVar a h k j y ∧
      frozenVar a h k j y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  unfold frozenVar
  have hterm : ∀ r ∈ Finset.range (k + 1), h ≤ stepVar a h (j + r) y ∧ stepVar a h (j + r) y ≤ M ^ 2 * h := by
    intro r hr
    have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hjr : ((j + r : ℕ) : ℝ) * h ≤ T := by
      have : ((j + r : ℕ) : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : j + r ≤ j + k)
      nlinarith
    exact stepVar_bounds ha hh hjr y
  constructor
  · calc ((k + 1 : ℕ) : ℝ) * h = ∑ _r ∈ Finset.range (k + 1), h := by simp
      _ ≤ ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y := Finset.sum_le_sum fun r hr => (hterm r hr).1
  · calc ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y
        ≤ ∑ _r ∈ Finset.range (k + 1), M ^ 2 * h := Finset.sum_le_sum fun r hr => (hterm r hr).2
      _ = M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by simp; ring

private lemma paramVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ paramVar a h k m u y ∧
      paramVar a h k m u y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    nlinarith
  have ⟨h1, h2⟩ := stepVar_bounds ha hh hm0 u
  cases k with
  | zero =>
    rw [paramVar_zero]; simpa using And.intro h1 h2
  | succ k =>
    rw [paramVar_succ]
    have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (m + 1) + k = m + (k + 1) := by omega
      rwa [this]
    have ⟨h3, h4⟩ := frozenVar_bounds ha hh hmk' y
    push_cast at h3 h4 ⊢
    constructor <;> linarith

private lemma continuous_paramGauss {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => gauss (paramVar a h k m u y) (y - u)) := by
  have hcont_pv : Continuous (fun u : ℝ => paramVar a h k m u y) := by
    unfold paramVar stepVar
    have ha_c : Continuous (fun u : ℝ => a ((m : ℝ) * h) u) :=
      ha.1.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hpv_pos : ∀ u : ℝ, 0 < paramVar a h k m u y := fun u =>
    lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hmk u y).1
  unfold gauss
  exact ((Continuous.sqrt (continuous_const.mul hcont_pv)).inv₀
    (fun u => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hpv_pos u))).ne')).mul
    (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).pow 2).neg).div
        (continuous_const.mul hcont_pv)
        (fun u => (mul_pos (by norm_num) (hpv_pos u)).ne')))

private lemma continuous_paramKernel {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => paramKernel a h k m u y) := by
  unfold paramKernel
  refine (continuous_paramGauss ha hh hmk y).sub ?_
  unfold frozenDens gauss; fun_prop

private lemma stepDens_conv_frozenDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + (k + 1) : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    (∫ z : ℝ, stepDens a h m u z * frozenDens a h k (m + 1) z y) =
      gauss (paramVar a h (k + 1) m u y) (y - u) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m (k + 1)
    nlinarith
  have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
    have : (m + 1) + k = m + (k + 1) := by omega
    rwa [this]
  have hv1 : 0 < stepVar a h m u := stepVar_pos ha hh hm0 u
  have hv2 : 0 < frozenVar a h k (m + 1) y :=
    lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hmk' y).1
  rw [paramVar_succ]
  exact gauss_conv hv1 hv2 u y

private lemma transDens_parametrix {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    transDens a h k j x y =
      frozenDens a h k j x y + paramKernel a h k j x y +
        ∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y := by
  cases k with
  | zero =>
    simp [transDens, paramKernel, paramVar_zero, stepDens]
  | succ k =>
    let F : ℕ → ℝ := fun m =>
      if hm : m = 0 then frozenDens a h (k + 1) j x y
      else if hm' : m ≤ k + 1 then
        ∫ u : ℝ, transDens a h (m - 1) j x u * frozenDens a h (k + 1 - m) (j + m) u y
      else transDens a h (k + 1) j x y
    have hF0 : F 0 = frozenDens a h (k + 1) j x y := by simp [F]
    have hFk2 : F (k + 2) = transDens a h (k + 1) j x y := by simp [F]
    have hF1 : F 1 = gauss (paramVar a h (k + 1) j x y) (y - x) := by
      have : F 1 = ∫ u : ℝ, stepDens a h j x u * frozenDens a h k (j + 1) u y := by
        simp [F, transDens]
      rw [this, stepDens_conv_frozenDens ha hh hjk x y]
    have hdiff0 : F 1 - F 0 = paramKernel a h (k + 1) j x y := by
      rw [hF1, hF0]; rfl
    have hdiff_d : ∀ d ∈ Finset.range (k + 1),
        F (d + 2) - F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - d) (j + d + 1) u y := by
      intro d hd
      have hdl : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d ≤ j + (k + 1))
        nlinarith
      have hrem : (((j + d + 1) + (k - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - d) = j + (k + 1) := by omega
        rwa [this]
      obtain ⟨hnnd, hled, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hF_d1 : F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y := by
        have h1 : d + 1 ≠ 0 := by omega
        have h2 : d + 1 ≤ k + 1 := by omega
        have h3 : k + 1 - (d + 1) = k - d := by omega
        have h4 : j + (d + 1) = j + d + 1 := by omega
        simp only [F, dif_neg h1, dif_pos h2, Nat.add_sub_cancel, h3, h4]
      have hF_d2 : F (d + 2) =
          ∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
        by_cases hdk : d = k
        · subst hdk
          have hnot : ¬ (d + 2 ≤ d + 1) := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          simp only [F, dif_neg hne0, dif_neg hnot, Nat.sub_self, paramVar_zero]
          exact transDens_step_right ha hh d j hjk x y
        · have hle2 : d + 2 ≤ k + 1 := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          have h3 : k + 1 - (d + 2) = k - d - 1 := by omega
          have h4 : j + (d + 2) = j + d + 2 := by omega
          have hkd_pos : k - d = (k - d - 1) + 1 := by omega
          have hF_eq : F (d + 2) =
              ∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y := by
            simp only [F, dif_neg hne0, dif_pos hle2, show d + 2 - 1 = d + 1 by omega, h3, h4]
          rw [hF_eq]
          have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
            have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + (k + 1))
            nlinarith
          have hstep_pos : (((j + d + 1) + (k - d - 1 + 1) : ℕ) : ℝ) * h ≤ T := by
            have : (j + d + 1) + (k - d - 1 + 1) = j + (k + 1) := by omega
            rwa [this]
          have hfr_pos : 0 < frozenVar a h (k - d - 1) (j + d + 2) y := by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            exact lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hidx y).1
          have hfr_le : ∀ z : ℝ, frozenDens a h (k - d - 1) (j + d + 2) z y ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := fun z => by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            have hv_lo : h ≤ frozenVar a h (k - d - 1) (j + d + 2) y := by
              have := (frozenVar_bounds ha hh hidx y).1
              have h1 : (1 : ℝ) ≤ ((k - d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d - 1 + 1)
              nlinarith
            calc frozenDens a h (k - d - 1) (j + d + 2) z y
                ≤ (Real.sqrt (2 * Real.pi * frozenVar a h (k - d - 1) (j + d + 2) y))⁻¹ :=
                  gauss_le_inv_sqrt hfr_pos _
              _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by gcongr
          have hfr_cont : Continuous (fun z : ℝ => frozenDens a h (k - d - 1) (j + d + 2) z y) := by
            unfold frozenDens gauss; fun_prop
          have hconv_u : ∀ u : ℝ,
              (∫ z : ℝ, stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
            intro u
            rw [hkd_pos]
            exact stepDens_conv_frozenDens ha hh hstep_pos u y
          have h_eq_ofReal :
              ENNReal.ofReal (∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              ENNReal.ofReal (∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
            obtain ⟨hnnd1, _, hsmd1, hintd1, _⟩ := transDens_props ha hh (d + 1) j hdj1
            have hint_L : Integrable (fun z : ℝ => transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
              refine ((hintd1 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd1.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  hfr_cont.stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun z => ?_
                have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd1 x z) hfr_nn)]
                exact mul_le_mul_of_nonneg_left (hfr_le z) (hnnd1 x z)
            have hint_R : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
              refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun u => ?_
                have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
                  have := (paramVar_bounds ha hh hrem u y).1
                  have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
                  nlinarith
                have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
                exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
            rw [ofReal_integral_eq_lintegral_ofReal hint_L
                  (ae_of_all _ fun z => mul_nonneg (hnnd1 x z) (gauss_nonneg hfr_pos _)),
                ofReal_integral_eq_lintegral_ofReal hint_R
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u)
                    (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))]
            have hL_in : ∀ z : ℝ,
                ENNReal.ofReal (transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
                ∫⁻ u : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro z
              rw [transDens_step_right ha hh d j hdj1 x z]
              have hint_u : Integrable (fun u : ℝ => transDens a h d j x u * stepDens a h (j + d + 1) u z) := by
                refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                    (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
                · refine ae_of_all _ fun u => ?_
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z))]
                  exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hdj1 u z) (hnnd x u)
              rw [ENNReal.ofReal_mul (integral_nonneg fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ofReal_integral_eq_lintegral_ofReal hint_u
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ← lintegral_mul_const (f := fun u => ENNReal.ofReal (transDens a h d j x u * stepDens a h (j + d + 1) u z)) _
                  (ENNReal.measurable_ofReal.comp
                    ((hsmd.measurable.comp (measurable_const.prodMk measurable_id)).mul
                      (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).measurable)))]
              refine lintegral_congr fun u => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)), mul_assoc]
            have hR_in : ∀ u : ℝ,
                ENNReal.ofReal (transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) =
                ∫⁻ z : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro u
              rw [← hconv_u u]
              have hint_z : Integrable (fun z : ℝ => stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
                refine ((integrable_stepDens_right ha hh hdj1 u).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact (((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
                    hfr_cont.stronglyMeasurable).aestronglyMeasurable
                · refine ae_of_all _ fun z => ?_
                  have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hdj1 u z) hfr_nn)]
                  exact mul_le_mul_of_nonneg_left (hfr_le z) (stepDens_nonneg ha hh hdj1 u z)
              rw [ENNReal.ofReal_mul (hnnd x u),
                ofReal_integral_eq_lintegral_ofReal hint_z
                  (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hdj1 u z) (gauss_nonneg hfr_pos _)),
                ← lintegral_const_mul (f := fun z => ENNReal.ofReal (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) _
                  (ENNReal.measurable_ofReal.comp
                    ((((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).measurable).mul
                      hfr_cont.measurable))]
              refine lintegral_congr fun z => (ENNReal.ofReal_mul (hnnd x u)).symm
            simp_rw [hL_in, hR_in]
            have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (transDens a h d j x p.1 *
                  (stepDens a h (j + d + 1) p.1 p.2 * frozenDens a h (k - d - 1) (j + d + 2) p.2 y))) :=
              ENNReal.measurable_ofReal.comp
                ((hsmd.measurable.comp (measurable_const.prodMk measurable_fst)).mul
                  ((continuous_stepDens ha hh hdj1).measurable.mul
                    (hfr_cont.measurable.comp measurable_snd)))
            exact (lintegral_lintegral_swap
              (f := fun u z => ENNReal.ofReal (transDens a h d j x u *
                (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)))
              hmeas_prod.aemeasurable).symm
          exact (ENNReal.ofReal_eq_ofReal_iff
            (integral_nonneg fun z => mul_nonneg ((transDens_props ha hh (d + 1) j hdj1).1 x z) (gauss_nonneg hfr_pos _))
            (integral_nonneg fun u => mul_nonneg (hnnd x u)
              (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))).mp h_eq_ofReal
      rw [hF_d2, hF_d1]
      have hint_pv : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
            have := (paramVar_bounds ha hh hrem u y).1
            have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
            nlinarith
          have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      have hint_fv : Integrable (fun u : ℝ => transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y) := by
        have hfv_lo : h ≤ frozenVar a h (k - d) (j + d + 1) y := by
          have := (frozenVar_bounds ha hh hrem y).1
          have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
          nlinarith
        have hfv_pos : 0 < frozenVar a h (k - d) (j + d + 1) y := lt_of_lt_of_le hh hfv_lo
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (by unfold frozenDens gauss; fun_prop : Continuous (fun u : ℝ => frozenDens a h (k - d) (j + d + 1) u y)).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hgle : frozenDens a h (k - d) (j + d + 1) u y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt hfv_pos _) (by gcongr)
          have hfr_nn : 0 ≤ frozenDens a h (k - d) (j + d + 1) u y := gauss_nonneg hfv_pos _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) hfr_nn)]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      rw [← integral_sub hint_pv hint_fv]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      unfold paramKernel; ring
    have htele : F (k + 2) - F 0 = (F 1 - F 0) + ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) := by
      have h1 := Finset.sum_range_sub (fun d => F (d + 1)) (k + 1)
      linarith
    have hsum_eq : ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) =
        ∑ d ∈ Finset.range (k + 1),
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k + 1 - 1 - d) (j + d + 1) u y :=
      Finset.sum_congr rfl fun d hd => by
        simpa [Nat.add_sub_cancel] using hdiff_d d hd
    rw [hdiff0, hF0, hFk2, hsum_eq] at htele
    linarith

-- ### Section 5: Pointwise Bounds on Frozen Kernels, Parametrix Kernels, and Differences

private lemma frozenDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    frozenDens a h k j x y ≤ 2 * M * gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ⟨hlo, hhi⟩ := frozenVar_bounds ha hh hjk y
  have hle_c0 : frozenVar a h k j y ≤ 4 * M ^ 2 * τ := by
    have : M ^ 2 * τ ≤ 4 * M ^ 2 * τ := by nlinarith
    exact le_trans hhi this
  calc frozenDens a h k j x y
      ≤ Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y) * gauss (4 * M ^ 2 * τ) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hτ hlo) hle_c0 (y - x)
    _ ≤ 2 * M * gauss (4 * M ^ 2 * τ) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (4 * M ^ 2 * τ) / frozenVar a h k j y ≤ (2 * M) ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hτ hlo)]
          nlinarith
        calc Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y)
            ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt h1
          _ = 2 * M := Real.sqrt_sq (by linarith)

private lemma abs_frozenDens_sub_le {T M L : ℝ} {a b : Coeff} (ha : regular T M a) (hb : regular T M b)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    |frozenDens a h k j x y - frozenDens b h k j x y| ≤
      9 * M ^ 2 * L * gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hVa := frozenVar_bounds ha hh hjk y
  have hVb := frozenVar_bounds hb hh hjk y
  have hVdiff : |frozenVar a h k j y - frozenVar b h k j y| ≤ 2 * M * L * τ := by
    unfold frozenVar
    rw [← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (k + 1), (stepVar a h (j + r) y - stepVar b h (j + r) y)|
        ≤ ∑ r ∈ Finset.range (k + 1), |stepVar a h (j + r) y - stepVar b h (j + r) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k + 1), (2 * M * L * h) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hmem : ((j + r : ℕ) : ℝ) * h ∈ Icc 0 T := by
            constructor
            · positivity
            · have : ((j + r : ℕ) : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : j + r ≤ j + k)
              nlinarith
          have ha_bd := (ha.2 _ hmem).1 y
          have hb_bd := (hb.2 _ hmem).1 y
          have hcl := (hab _ hmem).1 y
          unfold stepVar
          rw [show h * a (((j + r : ℕ) : ℝ) * h) y ^ 2 - h * b (((j + r : ℕ) : ℝ) * h) y ^ 2 =
              h * (a (((j + r : ℕ) : ℝ) * h) y + b (((j + r : ℕ) : ℝ) * h) y) *
                (a (((j + r : ℕ) : ℝ) * h) y - b (((j + r : ℕ) : ℝ) * h) y) by ring]
          rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
          calc h * (a (((j + r : ℕ) : ℝ) * h) y + b (((j + r : ℕ) : ℝ) * h) y) *
                |a (((j + r : ℕ) : ℝ) * h) y - b (((j + r : ℕ) : ℝ) * h) y|
              ≤ h * (2 * M) * L := by gcongr; linarith
            _ = 2 * M * L * h := by ring
      _ = 2 * M * L * τ := by dsimp [τ]; simp; ring
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg_mono : gauss (2 * (M ^ 2 * τ)) (y - x) ≤ Real.sqrt 2 * gauss (4 * M ^ 2 * τ) (y - x) := by
    have h1 := gauss_mono_var (by positivity : 0 < 2 * (M ^ 2 * τ))
      (show 2 * (M ^ 2 * τ) ≤ 4 * M ^ 2 * τ by nlinarith) (y - x)
    have hdiv : (4 * M ^ 2 * τ) / (2 * (M ^ 2 * τ)) = 2 := by
      have hne : M ^ 2 * τ ≠ 0 := by positivity
      field_simp [hne]; ring
    rwa [hdiv] at h1
  have h6sqrt2 : 6 * Real.sqrt 2 ≤ 9 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hg_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - x) := gauss_nonneg (by positivity) _
  calc |frozenDens a h k j x y - frozenDens b h k j x y|
      ≤ ((3 / τ) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - x)) *
          |frozenVar a h k j y - frozenVar b h k j y| :=
        abs_gauss_sub_le hτ hVa hVb (y - x)
    _ ≤ ((3 / τ) * M * (Real.sqrt 2 * gauss (4 * M ^ 2 * τ) (y - x))) * (2 * M * L * τ) := by
        rw [hsqrt_M]
        have h2nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - x) := gauss_nonneg (by positivity) _
        gcongr
    _ = (6 * Real.sqrt 2) * M ^ 2 * L * gauss (4 * M ^ 2 * τ) (y - x) := by
        field_simp [hτ.ne']; ring
    _ ≤ 9 * M ^ 2 * L * gauss (4 * M ^ 2 * τ) (y - x) := by
        gcongr

private lemma abs_paramKernel_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    |paramKernel a h k m u y| ≤
      18 * M ^ 4 * (h / Real.sqrt (((k + 1 : ℕ) : ℝ) * h)) *
        gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - u) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hV1 := paramVar_bounds ha hh hmk u y
  have hV2 := frozenVar_bounds ha hh hmk y
  have hm_mem : (m : ℝ) * h ∈ Icc 0 T := by
    constructor
    · positivity
    · have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      nlinarith
  have hdiff_eq : paramVar a h k m u y - frozenVar a h k m y =
      stepVar a h m u - stepVar a h m y := by
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hVdiff : |paramVar a h k m u y - frozenVar a h k m y| ≤ 2 * M ^ 2 * h * |y - u| := by
    rw [hdiff_eq]
    have ha_u := (ha.2 _ hm_mem).1 u
    have ha_y := (ha.2 _ hm_mem).1 y
    have ha_lip := (ha.2 _ hm_mem).2 u y
    unfold stepVar
    rw [show h * a ((m : ℝ) * h) u ^ 2 - h * a ((m : ℝ) * h) y ^ 2 =
        h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * (a ((m : ℝ) * h) u - a ((m : ℝ) * h) y) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm u y] at ha_lip
    calc h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * |a ((m : ℝ) * h) u - a ((m : ℝ) * h) y|
        ≤ h * (2 * M) * (M * |y - u|) := by gcongr; linarith
      _ = 2 * M ^ 2 * h * |y - u| := by ring
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg4_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - u) := gauss_nonneg (by positivity) _
  have hw_gauss : |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u) ≤
      3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by
    have h1 := mul_abs_gauss_le (by positivity : 0 < 2 * (M ^ 2 * τ)) (y - u)
    rw [show 2 * (2 * (M ^ 2 * τ)) = 4 * M ^ 2 * τ by ring] at h1
    have hsq : Real.sqrt (2 * (M ^ 2 * τ)) = Real.sqrt 2 * M * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]
      ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hsq] at h1
    calc |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)
        ≤ (2 * Real.sqrt 2) * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by linarith
      _ ≤ 3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by gcongr
  calc |paramKernel a h k m u y|
      ≤ ((3 / τ) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - u)) *
          |paramVar a h k m u y - frozenVar a h k m y| :=
        abs_gauss_sub_le hτ hV1 hV2 (y - u)
    _ ≤ ((3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M ^ 2 * h * |y - u|) := by
        rw [hsqrt_M]
        have hg2_nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - u) := gauss_nonneg (by positivity) _
        gcongr
    _ = (6 * M ^ 3 * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by ring
    _ ≤ (6 * M ^ 3 * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
    _ = 18 * M ^ 4 * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
        have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
        have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
        field_simp [hτ.ne', hτne]
        rw [hsqτ]; ring

private lemma abs_paramKernel_sub_le {T M L : ℝ} {a b : Coeff} (ha : regular T M a) (hb : regular T M b)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    |paramKernel a h k m u y - paramKernel b h k m u y| ≤
      180 * M ^ 5 * L * (h / Real.sqrt (((k + 1 : ℕ) : ℝ) * h)) *
        gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - u) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let Va1 := paramVar a h k m u y
  let Va2 := frozenVar a h k m y
  let Vb1 := paramVar b h k m u y
  let Vb2 := frozenVar b h k m y
  have hVa1 : Va1 ∈ Icc τ (M ^ 2 * τ) := paramVar_bounds ha hh hmk u y
  have hVa2 : Va2 ∈ Icc τ (M ^ 2 * τ) := frozenVar_bounds ha hh hmk y
  have hVb1 : Vb1 ∈ Icc τ (M ^ 2 * τ) := paramVar_bounds hb hh hmk u y
  have hVb2 : Vb2 ∈ Icc τ (M ^ 2 * τ) := frozenVar_bounds hb hh hmk y
  have hm_mem : (m : ℝ) * h ∈ Icc 0 T := by
    constructor
    · positivity
    · have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      nlinarith
  have hDa_eq : Va1 - Va2 = stepVar a h m u - stepVar a h m y := by
    dsimp only [Va1, Va2]
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hDb_eq : Vb1 - Vb2 = stepVar b h m u - stepVar b h m y := by
    dsimp only [Vb1, Vb2]
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hDb_bd : |Vb1 - Vb2| ≤ 2 * M ^ 2 * h * |y - u| := by
    rw [hDb_eq]
    have hb_u := (hb.2 _ hm_mem).1 u
    have hb_y := (hb.2 _ hm_mem).1 y
    have hb_lip := (hb.2 _ hm_mem).2 u y
    unfold stepVar
    rw [show h * b ((m : ℝ) * h) u ^ 2 - h * b ((m : ℝ) * h) y ^ 2 =
        h * (b ((m : ℝ) * h) u + b ((m : ℝ) * h) y) * (b ((m : ℝ) * h) u - b ((m : ℝ) * h) y) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm u y] at hb_lip
    calc h * (b ((m : ℝ) * h) u + b ((m : ℝ) * h) y) * |b ((m : ℝ) * h) u - b ((m : ℝ) * h) y|
        ≤ h * (2 * M) * (M * |y - u|) := by gcongr; linarith
      _ = 2 * M ^ 2 * h * |y - u| := by ring
  have hDdiff_bd : |(Va1 - Va2) - (Vb1 - Vb2)| ≤ 4 * M * L * h * |y - u| := by
    rw [hDa_eq, hDb_eq]
    unfold stepVar
    set au := a ((m : ℝ) * h) u
    set ay := a ((m : ℝ) * h) y
    set bu := b ((m : ℝ) * h) u
    set by_ := b ((m : ℝ) * h) y
    have hau := (ha.2 _ hm_mem).1 u
    have hay := (ha.2 _ hm_mem).1 y
    have hbu := (hb.2 _ hm_mem).1 u
    have hby := (hb.2 _ hm_mem).1 y
    have hlip_a := (ha.2 _ hm_mem).2 u y
    have hlip_b := (hb.2 _ hm_mem).2 u y
    have hcl_y := (hab _ hm_mem).1 y
    have hcl_lip := (hab _ hm_mem).2 u y
    rw [abs_sub_comm u y] at hlip_a hlip_b hcl_lip
    have hid : (h * au ^ 2 - h * ay ^ 2) - (h * bu ^ 2 - h * by_ ^ 2) =
        h * (((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))) := by ring
    rw [hid, abs_mul, abs_of_pos hh]
    have htri : |((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))| ≤
        |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * (|au - ay| + |bu - by_|) := by
      calc _ ≤ |((au - bu) - (ay - by_)) * (au + bu)| + |(ay - by_) * ((au - ay) + (bu - by_))| := abs_add_le _ _
        _ = |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * |(au - ay) + (bu - by_)| := by rw [abs_mul, abs_mul]
        _ ≤ |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * (|au - ay| + |bu - by_|) := by
            gcongr; exact abs_add_le _ _
    have h1 : |au + bu| ≤ 2 * M := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |(au - bu) - (ay - by_)| * |au + bu| ≤ (L * |y - u|) * (2 * M) :=
      mul_le_mul hcl_lip h1 (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
    have h3 : |ay - by_| * (|au - ay| + |bu - by_|) ≤ L * (2 * M * |y - u|) :=
      mul_le_mul hcl_y (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hL
    have h4 : |((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))| ≤
        4 * M * L * |y - u| := by linarith
    nlinarith
  have hstep_diff : ∀ (r : ℕ) (z : ℝ), (r : ℝ) * h ≤ T →
      |stepVar a h r z - stepVar b h r z| ≤ 2 * M * L * h := by
    intro r z hr
    have hmem : (r : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hr⟩
    have ha_bd := (ha.2 _ hmem).1 z
    have hb_bd := (hb.2 _ hmem).1 z
    have hcl := (hab _ hmem).1 z
    unfold stepVar
    rw [show h * a ((r : ℝ) * h) z ^ 2 - h * b ((r : ℝ) * h) z ^ 2 =
        h * (a ((r : ℝ) * h) z + b ((r : ℝ) * h) z) * (a ((r : ℝ) * h) z - b ((r : ℝ) * h) z) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    calc h * (a ((r : ℝ) * h) z + b ((r : ℝ) * h) z) * |a ((r : ℝ) * h) z - b ((r : ℝ) * h) z|
        ≤ h * (2 * M) * L := by gcongr; linarith
      _ = 2 * M * L * h := by ring
  have hV2_diff : |Va2 - Vb2| ≤ 2 * M * L * τ := by
    dsimp only [Va2, Vb2]; unfold frozenVar
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ r ∈ Finset.range (k + 1), |stepVar a h (m + r) y - stepVar b h (m + r) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k + 1), (2 * M * L * h) := by
          refine Finset.sum_le_sum fun r hr => hstep_diff (m + r) y ?_
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have : ((m + r : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + r ≤ m + k)
          nlinarith
      _ = 2 * M * L * τ := by dsimp [τ]; simp; ring
  have hV1_diff : |Va1 - Vb1| ≤ 2 * M * L * τ := by
    dsimp only [Va1, Vb1]; unfold paramVar
    rw [show (stepVar a h m u + ∑ r ∈ Finset.range k, stepVar a h (m + 1 + r) y) -
        (stepVar b h m u + ∑ r ∈ Finset.range k, stepVar b h (m + 1 + r) y) =
        (stepVar a h m u - stepVar b h m u) +
        ∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y) by
      rw [Finset.sum_sub_distrib]; ring]
    have hsum_le : |∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y)| ≤
        (k : ℝ) * (2 * M * L * h) := by
      calc _ ≤ ∑ r ∈ Finset.range k, |stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range k, (2 * M * L * h) := by
            refine Finset.sum_le_sum fun r hr => hstep_diff (m + 1 + r) y ?_
            have hr' : r < k := Finset.mem_range.mp hr
            have : ((m + 1 + r : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 + r ≤ m + k)
            nlinarith
        _ = (k : ℝ) * (2 * M * L * h) := by simp
    have hfirst := hstep_diff m u hm_mem.2
    calc _ ≤ |stepVar a h m u - stepVar b h m u| +
            |∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y)| := abs_add_le _ _
      _ ≤ 2 * M * L * h + (k : ℝ) * (2 * M * L * h) := add_le_add hfirst hsum_le
      _ = 2 * M * L * τ := by dsimp [τ]; push_cast; ring
  have hPa : paramKernel a h k m u y = ∫ θ in (0 : ℝ)..1, (Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u) :=
    gauss_sub_eq_integral (lt_of_lt_of_le hτ hVa1.1) (lt_of_lt_of_le hτ hVa2.1) (y - u)
  have hPb : paramKernel b h k m u y = ∫ θ in (0 : ℝ)..1, (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u) :=
    gauss_sub_eq_integral (lt_of_lt_of_le hτ hVb1.1) (lt_of_lt_of_le hτ hVb2.1) (y - u)
  have hcont_a : ContinuousOn (fun θ : ℝ => (Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u)) (Set.uIcc 0 1) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hp : 0 < Va2 + θ * (Va1 - Va2) := by
      have : Va2 + θ * (Va1 - Va2) = (1 - θ) * Va2 + θ * Va1 := by ring
      rw [this]
      have h1 : τ ≤ (1 - θ) * Va2 + θ * Va1 := by
        calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Va2 + θ * Va1 := add_le_add
              (mul_le_mul_of_nonneg_left hVa2.1 (by linarith [hθ.2]))
              (mul_le_mul_of_nonneg_left hVa1.1 hθ.1)
      linarith
    have hlin : ContinuousAt (fun s : ℝ => Va2 + s * (Va1 - Va2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t (y - u)) (Va2 + θ * (Va1 - Va2)) :=
      (hasDerivAt_dgauss hp (y - u)).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (Va2 + s * (Va1 - Va2)) (y - u)) θ :=
      ContinuousAt.comp (f := fun s : ℝ => Va2 + s * (Va1 - Va2)) (g := fun t : ℝ => dgauss t (y - u)) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hcont_b : ContinuousOn (fun θ : ℝ => (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u)) (Set.uIcc 0 1) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hp : 0 < Vb2 + θ * (Vb1 - Vb2) := by
      have : Vb2 + θ * (Vb1 - Vb2) = (1 - θ) * Vb2 + θ * Vb1 := by ring
      rw [this]
      have h1 : τ ≤ (1 - θ) * Vb2 + θ * Vb1 := by
        calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Vb2 + θ * Vb1 := add_le_add
              (mul_le_mul_of_nonneg_left hVb2.1 (by linarith [hθ.2]))
              (mul_le_mul_of_nonneg_left hVb1.1 hθ.1)
      linarith
    have hlin : ContinuousAt (fun s : ℝ => Vb2 + s * (Vb1 - Vb2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t (y - u)) (Vb2 + θ * (Vb1 - Vb2)) :=
      (hasDerivAt_dgauss hp (y - u)).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (Vb2 + s * (Vb1 - Vb2)) (y - u)) θ :=
      ContinuousAt.comp (f := fun s : ℝ => Vb2 + s * (Vb1 - Vb2)) (g := fun t : ℝ => dgauss t (y - u)) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  rw [hPa, hPb, ← intervalIntegral.integral_sub hcont_a.intervalIntegrable hcont_b.intervalIntegrable]
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg4_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - u) := gauss_nonneg (by positivity) _
  have hw_gauss : |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u) ≤
      3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by
    have h1 := mul_abs_gauss_le (by positivity : 0 < 2 * (M ^ 2 * τ)) (y - u)
    rw [show 2 * (2 * (M ^ 2 * τ)) = 4 * M ^ 2 * τ by ring] at h1
    have hsq : Real.sqrt (2 * (M ^ 2 * τ)) = Real.sqrt 2 * M * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]
      ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hsq] at h1
    calc |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)
        ≤ (2 * Real.sqrt 2) * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by linarith
      _ ≤ 3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by gcongr
  have hintegrand : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u) -
        (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u)‖ ≤
      180 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
    intro θ hθ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    let va := Va2 + θ * (Va1 - Va2)
    let vb := Vb2 + θ * (Vb1 - Vb2)
    have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hva : va ∈ Icc τ (M ^ 2 * τ) := by
      have hva_eq : va = (1 - θ) * Va2 + θ * Va1 := by dsimp [va]; ring
      rw [hva_eq]
      refine ⟨?_, ?_⟩
      · calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Va2 + θ * Va1 := add_le_add (mul_le_mul_of_nonneg_left hVa2.1 hθ1) (mul_le_mul_of_nonneg_left hVa1.1 hθ0)
      · calc (1 - θ) * Va2 + θ * Va1
            ≤ (1 - θ) * (M ^ 2 * τ) + θ * (M ^ 2 * τ) := add_le_add (mul_le_mul_of_nonneg_left hVa2.2 hθ1) (mul_le_mul_of_nonneg_left hVa1.2 hθ0)
          _ = M ^ 2 * τ := by ring
    have hvb : vb ∈ Icc τ (M ^ 2 * τ) := by
      have hvb_eq : vb = (1 - θ) * Vb2 + θ * Vb1 := by dsimp [vb]; ring
      rw [hvb_eq]
      refine ⟨?_, ?_⟩
      · calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Vb2 + θ * Vb1 := add_le_add (mul_le_mul_of_nonneg_left hVb2.1 hθ1) (mul_le_mul_of_nonneg_left hVb1.1 hθ0)
      · calc (1 - θ) * Vb2 + θ * Vb1
            ≤ (1 - θ) * (M ^ 2 * τ) + θ * (M ^ 2 * τ) := add_le_add (mul_le_mul_of_nonneg_left hVb2.2 hθ1) (mul_le_mul_of_nonneg_left hVb1.2 hθ0)
          _ = M ^ 2 * τ := by ring
    have hvab : |va - vb| ≤ 2 * M * L * τ := by
      have hlin : va - vb = (1 - θ) * (Va2 - Vb2) + θ * (Va1 - Vb1) := by dsimp [va, vb]; ring
      rw [hlin]
      calc |(1 - θ) * (Va2 - Vb2) + θ * (Va1 - Vb1)|
          ≤ |(1 - θ) * (Va2 - Vb2)| + |θ * (Va1 - Vb1)| := abs_add_le _ _
        _ = (1 - θ) * |Va2 - Vb2| + θ * |Va1 - Vb1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * (2 * M * L * τ) + θ * (2 * M * L * τ) :=
            add_le_add (mul_le_mul_of_nonneg_left hV2_diff hθ1) (mul_le_mul_of_nonneg_left hV1_diff hθ0)
        _ = 2 * M * L * τ := by ring
    have hg2_nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - u) := gauss_nonneg (by positivity) _
    have hdg_a : |dgauss va (y - u)| ≤ (3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u) := by
      have hva_pos : 0 < va := lt_of_lt_of_le hτ hva.1
      calc |dgauss va (y - u)|
          ≤ (3 / va) * gauss (2 * va) (y - u) := abs_dgauss_le hva_pos (y - u)
        _ ≤ (3 / τ) * (Real.sqrt ((2 * (M ^ 2 * τ)) / (2 * va)) * gauss (2 * (M ^ 2 * τ)) (y - u)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hτ hva.1)
              (gauss_mono_var (by positivity) (by linarith [hva.2]) (y - u))
              (gauss_nonneg (by positivity) _) (by positivity)
        _ ≤ (3 / τ) * (M * gauss (2 * (M ^ 2 * τ)) (y - u)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg2_nn) (by positivity)
            have h1 : (2 * (M ^ 2 * τ)) / (2 * va) ≤ M ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [hva.1]
            calc Real.sqrt ((2 * (M ^ 2 * τ)) / (2 * va))
                ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
              _ = M := Real.sqrt_sq (by linarith)
        _ = (3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u) := by ring
    have hdg_diff : |dgauss va (y - u) - dgauss vb (y - u)| ≤
        ((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ) := by
      calc |dgauss va (y - u) - dgauss vb (y - u)|
          ≤ ((12 / τ ^ 2) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - u)) * |va - vb| :=
            abs_dgauss_sub_le hτ hva hvb (y - u)
        _ ≤ ((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ) := by
            rw [hsqrt_M]; gcongr
    have hsplit : (Va1 - Va2) * dgauss va (y - u) - (Vb1 - Vb2) * dgauss vb (y - u) =
        ((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u) +
        (Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u)) := by ring
    rw [Real.norm_eq_abs]
    change |(Va1 - Va2) * dgauss va (y - u) - (Vb1 - Vb2) * dgauss vb (y - u)| ≤ _
    rw [hsplit]
    have hterm1 : |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u)| ≤
        36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
      rw [abs_mul]
      calc |(Va1 - Va2) - (Vb1 - Vb2)| * |dgauss va (y - u)|
          ≤ (4 * M * L * h * |y - u|) * ((3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) :=
            mul_le_mul hDdiff_bd hdg_a (abs_nonneg _) (by positivity)
        _ = (12 * M ^ 2 * L * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by ring
        _ ≤ (12 * M ^ 2 * L * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
        _ = 36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
            have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
            have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
            field_simp [hτ.ne', hτne]
            rw [hsqτ]; ring
    have hterm2 : |(Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))| ≤
        144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
      rw [abs_mul]
      calc |Vb1 - Vb2| * |dgauss va (y - u) - dgauss vb (y - u)|
          ≤ (2 * M ^ 2 * h * |y - u|) *
              (((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ)) :=
            mul_le_mul hDb_bd hdg_diff (abs_nonneg _) (by positivity)
        _ = (48 * M ^ 4 * L * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by
            field_simp [hτ.ne']; ring
        _ ≤ (48 * M ^ 4 * L * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
        _ = 144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
            have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
            have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
            field_simp [hτ.ne', hτne]
            rw [hsqτ]; ring
    have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM (by decide)
    calc |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u) +
            (Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))|
        ≤ |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u)| +
            |(Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))| := abs_add_le _ _
      _ ≤ 36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) +
            144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) :=
          add_le_add hterm1 hterm2
      _ ≤ 36 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) +
            144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
          gcongr
      _ = 180 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand
  simpa [Real.norm_eq_abs, τ] using hnorm

-- ### Section 6: Exponentially-Weighted Strong Induction and Final Theorem

private lemma transDens_gauss_bound {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h k j x y ≤
        K0 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 k
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hhalf : C1 * (3 / Real.sqrt lam) = 1 / 2 := by
    dsimp only [lam]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C1)]
    field_simp [hC1.ne']; ring
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
      nlinarith
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hτ_le_T : τ ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + k + 1)
      dsimp [τ]; nlinarith
    have hh_le_τ : h ≤ τ := by
      dsimp [τ]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h_div_sqrt : h / Real.sqrt τ ≤ Real.sqrt T := by
      have h1 : h / Real.sqrt τ ≤ Real.sqrt h := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ)]
        calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ Real.sqrt h * Real.sqrt τ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_le_τ) (Real.sqrt_nonneg _)
      exact le_trans h1 (Real.sqrt_le_sqrt (le_trans hh_le_τ hτ_le_T))
    rw [transDens_parametrix ha hh hjk x y]
    have hfr : frozenDens a h k j x y ≤ 2 * M * gauss (c0 * τ) (y - x) :=
      frozenDens_le ha hM hh hjk x y
    have hpk0 : paramKernel a h k j x y ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
      calc paramKernel a h k j x y
          ≤ |paramKernel a h k j x y| := le_abs_self _
        _ ≤ C1 * (h / Real.sqrt τ) * gauss (c0 * τ) (y - x) := abs_paramKernel_le ha hM hh hjk x y
        _ ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
            have hg := gauss_nonneg (mul_pos hc0 hτ) (y - x)
            gcongr
    have hterm_d : ∀ d ∈ Finset.range k,
        (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) *
            (Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) *
            gauss (c0 * τ) (y - x) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + k + 1)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + d)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      obtain ⟨hnnd, _, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hih_d : ∀ u : ℝ, transDens a h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => ih d hdk j hdj1 x u
      have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := by
        intro u
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      let K_d : ℝ := K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hint_dom : Integrable (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hcont : Continuous (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hcont.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1_nn : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2_nn : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1_nn hg2_nn))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ K_d * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by
                gcongr
            _ = K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hint_lhs : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine hint_dom.mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnd x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
            _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      have hexp_eq : Real.exp (lam * τ1) = Real.exp (lam * τ) * Real.exp (-(lam * τ2)) := by
        rw [← Real.exp_add]; congr 1; rw [← hτ12]; ring
      calc (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y)
          ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono hint_lhs hint_dom fun u => ?_
            have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y
                ≤ transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hnnd x u)
              _ ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                    (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                  mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = K0 * C1 * Real.exp (lam * τ) * (Real.exp (-(lam * τ2)) * (h / Real.sqrt τ2)) * gauss (c0 * τ) (y - x) := by
            dsimp only [K_d]; rw [hexp_eq]; ring
    have hsum_le : (∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have h1 : (∑ d ∈ Finset.range k,
            ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) *
            ∑ d ∈ Finset.range k,
              Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        linarith [hterm_d d hd]
      have hbij : (∑ d ∈ Finset.range k,
            Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
          ∑ r ∈ Finset.Icc 1 k, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) := by
        refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_range] at hd1 hd2; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rw [mul_assoc]
      have h2 := sum_exp_neg_div_sqrt_le hh hlam k
      have hfac_nn : 0 ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) :=
        mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ) _)
      calc _ ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) * (3 / Real.sqrt lam) := by
            rw [hbij] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nn)
        _ = (C1 * (3 / Real.sqrt lam)) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
        _ = (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hhalf]
    have hexp_ge1 : 1 ≤ Real.exp (lam * τ) := Real.one_le_exp (by positivity)
    have hg_nn : 0 ≤ gauss (c0 * τ) (y - x) := gauss_nonneg (mul_pos hc0 hτ) _
    have hfirst_le : (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have hK0_half : (1 / 2 : ℝ) * K0 = 2 * M + C1 * Real.sqrt T := by dsimp [K0]; ring
      rw [hK0_half]
      have hpos : 0 ≤ 2 * M + C1 * Real.sqrt T := by positivity
      calc (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x)
          = ((2 * M + C1 * Real.sqrt T) * 1) * gauss (c0 * τ) (y - x) := by ring
        _ ≤ ((2 * M + C1 * Real.sqrt T) * Real.exp (lam * τ)) * gauss (c0 * τ) (y - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge1 hpos) hg_nn
    linarith

private lemma transDens_diff_bound {T M L : ℝ} (hT : 0 < T) (hM : 1 ≤ M) (hL : 0 ≤ L)
    {a b : Coeff} (ha : regular T M a) (hb : regular T M b) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    let C2 : ℝ := 9 * M ^ 2
    let C3 : ℝ := 180 * M ^ 5
    let K1 : ℝ := 2 * (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam))
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      |transDens a h k j x y - transDens b h k j x y| ≤
        K1 * L * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 C2 C3 K1 k
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hhalf : C1 * (3 / Real.sqrt lam) = 1 / 2 := by
    dsimp only [lam]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C1)]
    field_simp [hC1.ne']; ring
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
      nlinarith
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hτ_le_T : τ ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + k + 1)
      dsimp [τ]; nlinarith
    have hh_le_τ : h ≤ τ := by
      dsimp [τ]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h_div_sqrt : h / Real.sqrt τ ≤ Real.sqrt T := by
      have h1 : h / Real.sqrt τ ≤ Real.sqrt h := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ)]
        calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ Real.sqrt h * Real.sqrt τ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_le_τ) (Real.sqrt_nonneg _)
      exact le_trans h1 (Real.sqrt_le_sqrt (le_trans hh_le_τ hτ_le_T))
    rw [transDens_parametrix ha hh hjk x y, transDens_parametrix hb hh hjk x y]
    have hdecomp : (frozenDens a h k j x y + paramKernel a h k j x y +
          ∑ d ∈ Finset.range k, ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
        (frozenDens b h k j x y + paramKernel b h k j x y +
          ∑ d ∈ Finset.range k, ∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y) =
        (frozenDens a h k j x y - frozenDens b h k j x y) +
        (paramKernel a h k j x y - paramKernel b h k j x y) +
        ∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have hfr_diff : |frozenDens a h k j x y - frozenDens b h k j x y| ≤ C2 * L * gauss (c0 * τ) (y - x) :=
      abs_frozenDens_sub_le ha hb hM hL hab hh hjk x y
    have hpk_diff0 : |paramKernel a h k j x y - paramKernel b h k j x y| ≤ C3 * Real.sqrt T * L * gauss (c0 * τ) (y - x) := by
      calc |paramKernel a h k j x y - paramKernel b h k j x y|
          ≤ C3 * L * (h / Real.sqrt τ) * gauss (c0 * τ) (y - x) :=
            abs_paramKernel_sub_le ha hb hM hL hab hh hjk x y
        _ ≤ C3 * L * Real.sqrt T * gauss (c0 * τ) (y - x) := by
            have hg := gauss_nonneg (mul_pos hc0 hτ) (y - x); gcongr
        _ = C3 * Real.sqrt T * L * gauss (c0 * τ) (y - x) := by ring
    have hterm_d : ∀ d ∈ Finset.range k,
        |(∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
         (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)| ≤
        (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) *
          (Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) *
          gauss (c0 * τ) (y - x) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + k + 1)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + d)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      obtain ⟨hnna, _, hsma, hinta, _⟩ := transDens_props ha hh d j hdj
      obtain ⟨hnnb, _, hsmb, hintb, _⟩ := transDens_props hb hh d j hdj
      have hpa_bd : ∀ u : ℝ, transDens a h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => transDens_gauss_bound hT hM ha hh d j hdj1 x u
      have hpb_bd : ∀ u : ℝ, transDens b h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => transDens_gauss_bound hT hM hb hh d j hdj1 x u
      have hdiff_d : ∀ u : ℝ, |transDens a h d j x u - transDens b h d j x u| ≤
          K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => ih d hdk j hdj1 x u
      have hpk_a : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      have hpk_b : ∀ u : ℝ, |paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le hb hM hh hrem u y
      have hpk_diff : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y -
            paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
          C3 * L * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C3] using abs_paramKernel_sub_le ha hb hM hL hab hh hrem u y
      have hint_g2 : ∀ (M_c : ℝ), 0 ≤ M_c →
          Integrable (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        intro M_c hMc
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hc : Continuous (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hc.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1_nn : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2_nn : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMc (mul_nonneg hg1_nn hg2_nn))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ M_c * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
            _ = M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hint_a : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine (hint_g2 (K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
        · exact ((hsma.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnna x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hpa_bd u) (hpk_a u) (abs_nonneg _) h1nn
            _ = K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2)) *
                  (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
      have hint_b : Integrable (fun u : ℝ => transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y) := by
        refine (hint_g2 (K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
        · exact ((hsmb.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel hb hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnb x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens b h d j x u * |paramKernel b h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hpb_bd u) (hpk_b u) (abs_nonneg _) h1nn
            _ = K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2)) *
                  (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
      rw [← integral_sub hint_a hint_b]
      let K_d : ℝ := (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ1) * (h / Real.sqrt τ2)
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      have hexp_eq : Real.exp (lam * τ1) = Real.exp (lam * τ) * Real.exp (-(lam * τ2)) := by
        rw [← Real.exp_add]; congr 1; rw [← hτ12]; ring
      calc |∫ u : ℝ, (transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
              transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)|
          ≤ ∫ u : ℝ, |transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
              transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u : ℝ =>
                transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
                transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)
        _ ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono (hint_a.sub hint_b).abs (hint_g2 K_d hKd_nn) fun u => ?_
            have hsp : transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
                transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y =
                transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                  paramKernel b h (k - 1 - d) (j + d + 1) u y) +
                (transDens a h d j x u - transDens b h d j x u) *
                  paramKernel b h (k - 1 - d) (j + d + 1) u y := by ring
            rw [hsp]
            have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            have h2nn : 0 ≤ K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            have ht1 : |transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                  paramKernel b h (k - 1 - d) (j + d + 1) u y)| ≤
                (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C3 * L * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) := by
              rw [abs_mul, abs_of_nonneg (hnna x u)]
              exact mul_le_mul (hpa_bd u) (hpk_diff u) (abs_nonneg _) h1nn
            have ht2 : |(transDens a h d j x u - transDens b h d j x u) *
                  paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
                (K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) := by
              rw [abs_mul]
              exact mul_le_mul (hdiff_d u) (hpk_b u) (abs_nonneg _) h2nn
            calc _ ≤ |transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                      paramKernel b h (k - 1 - d) (j + d + 1) u y)| +
                    |(transDens a h d j x u - transDens b h d j x u) *
                      paramKernel b h (k - 1 - d) (j + d + 1) u y| := abs_add_le _ _
              _ ≤ _ := add_le_add ht1 ht2
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) *
              (Real.exp (-(lam * τ2)) * (h / Real.sqrt τ2)) * gauss (c0 * τ) (y - x) := by
            dsimp only [K_d]; rw [hexp_eq]; ring
    have hsum_le : |∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
        (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have h1 : |∑ d ∈ Finset.range k,
            ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
             (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
          (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) *
            ∑ d ∈ Finset.range k,
              Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
        calc _ ≤ ∑ d ∈ Finset.range k,
                |(∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
                 (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun d hd => ?_
              linarith [hterm_d d hd]
      have hbij : (∑ d ∈ Finset.range k,
            Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
          ∑ r ∈ Finset.Icc 1 k, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) := by
        refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_range] at hd1 hd2; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rw [mul_assoc]
      have h2 := sum_exp_neg_div_sqrt_le hh hlam k
      have hfac_nn : 0 ≤ (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) :=
        mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ) _)
      calc _ ≤ (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) * (3 / Real.sqrt lam) := by
            rw [hbij] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nn)
        _ = (K0 * C3 * (3 / Real.sqrt lam) + (C1 * (3 / Real.sqrt lam)) * K1) *
              L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
        _ = (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) *
              L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hhalf]
    have hexp_ge1 : 1 ≤ Real.exp (lam * τ) := Real.one_le_exp (by positivity)
    have hg_nn : 0 ≤ gauss (c0 * τ) (y - x) := gauss_nonneg (mul_pos hc0 hτ) _
    have htri : |(frozenDens a h k j x y - frozenDens b h k j x y) +
          (paramKernel a h k j x y - paramKernel b h k j x y) +
          ∑ d ∈ Finset.range k,
            ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
             (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
        |frozenDens a h k j x y - frozenDens b h k j x y| +
        |paramKernel a h k j x y - paramKernel b h k j x y| +
        |∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hfirst_le : (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x) ≤
        (C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have hnn1 : 0 ≤ (C2 + C3 * Real.sqrt T) * L := by positivity
      calc (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x)
          = ((C2 + C3 * Real.sqrt T) * L * 1) * gauss (c0 * τ) (y - x) := by ring
        _ ≤ ((C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ)) * gauss (c0 * τ) (y - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge1 hnn1) hg_nn
    have hK1_id : C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1 = K1 := by
      dsimp [K1]; ring
    calc _ ≤ (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x) +
            (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
          linarith
      _ ≤ (C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) +
            (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
          linarith
      _ = (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) *
            L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
      _ = K1 * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hK1_id]

lemma main_proof : OMA.R_mo_417861_R1.H1 := by
  intro T M hT hM
  let c0 : ℝ := 4 * M ^ 2
  let C1 : ℝ := 18 * M ^ 4
  let lam : ℝ := (6 * C1) ^ 2
  let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
  let C2 : ℝ := 9 * M ^ 2
  let C3 : ℝ := 180 * M ^ 5
  let K1 : ℝ := 2 * (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam))
  let A : ℝ := K1 * Real.exp (lam * T) / Real.sqrt (2 * Real.pi * c0)
  let c : ℝ := 1 / (4 * c0)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨A, c, hA, hc, ?_⟩
  intro a b ha hb L hL hab N t ht x
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht.1 (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hN1_eq : ((0 + N + 1 : ℕ) : ℝ) * h = t := by
    dsimp [h]; simp only [zero_add]
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hne]
  have hN1_le : ((0 + N + 1 : ℕ) : ℝ) * h ≤ T := by rw [hN1_eq]; exact ht.2
  have hN0_le : ((0 + N : ℕ) : ℝ) * h ≤ T := by
    have : ((0 + N : ℕ) : ℝ) ≤ ((0 + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (0 + N)
    nlinarith
  have hpa := transDens_props ha hh N 0 hN0_le
  have hpb := transDens_props hb hh N 0 hN0_le
  refine ⟨transDens a h N 0 x, transDens b h N 0 x,
    hpa.2.2.2.1 x, hpb.2.2.2.1 x, hpa.2.2.2.2 x, hpb.2.2.2.2 x, ?_, ?_, ?_⟩
  · unfold grid
    have hh' : t / (N + 1 : ℝ) = h := by dsimp [h]; push_cast; rfl
    rw [hh']
    exact backward_eq_setIntegral_transDens ha hh N 0 hN0_le x
  · unfold grid
    have hh' : t / (N + 1 : ℝ) = h := by dsimp [h]; push_cast; rfl
    rw [hh']
    exact backward_eq_setIntegral_transDens hb hh N 0 hN0_le x
  · intro y
    have hdiff := transDens_diff_bound hT hM hL ha hb hab hh N 0 hN1_le x y
    have ht_eq : ((N + 1 : ℕ) : ℝ) * h = t := by simpa using hN1_eq
    rw [ht_eq] at hdiff
    have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le)
    have hgauss_eq : gauss (c0 * t) (y - x) =
        (Real.sqrt (2 * Real.pi * c0))⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (-(2 * c / t) * (y - x) ^ 2) := by
      unfold gauss
      have hsq : Real.sqrt (2 * Real.pi * (c0 * t)) = Real.sqrt (2 * Real.pi * c0) * Real.sqrt t := by
        rw [show 2 * Real.pi * (c0 * t) = (2 * Real.pi * c0) * t by ring,
          Real.sqrt_mul (by positivity)]
      rw [hsq, mul_inv]
      congr 2
      dsimp only [c]
      field_simp [hc0.ne', ht.1.ne']; ring
    calc |transDens a h N 0 x y - transDens b h N 0 x y|
        ≤ K1 * L * Real.exp (lam * t) * gauss (c0 * t) (y - x) := hdiff
      _ ≤ K1 * L * Real.exp (lam * T) * gauss (c0 * t) (y - x) := by
          have hg := gauss_nonneg (mul_pos hc0 ht.1) (y - x); gcongr
      _ = (A * L / Real.sqrt t) * Real.exp (-(2 * c / t) * (y - x) ^ 2) := by
          rw [hgauss_eq]; dsimp only [A]; ring

end
end OMA.P_mo_417861_R1_H1

theorem OMA.solution : OMA.R_mo_417861_R1.H1 :=
  OMA.P_mo_417861_R1_H1.main_proof
