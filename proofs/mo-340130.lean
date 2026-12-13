import OMAStatements.S_mo_340130
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal Classical

namespace MO340130Disproof

/-! ### Part 1: Elementary polynomial inequality and Beta moment bound -/

private lemma poly_ineq {u1 u2 : ℝ} (hu1_lo : 0 ≤ u1) (hu1_hi : u1 ≤ 1 / 4)
    (hu2_lo : 0 ≤ u2) (hu2_hi : u2 ≤ 3 / 4) :
    6 * (u1 + u2) ^ 2 * (1 - (u1 + u2)) ^ 2 - (u1 + u2) * (1 - (u1 + u2)) ≤
      (-7 / 8 : ℝ) * (u1 + u2) ^ 2 + (25 / 4 : ℝ) * u1 ^ 2 + (-15 / 16 : ℝ) * u1 + u2 := by
  set u : ℝ := u1 + u2
  suffices h16 : 0 ≤ (100 * u1 ^ 2 - 31 * u1) + (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) by
    have heq :
        16 * (((-7 / 8 : ℝ) * u ^ 2 + (25 / 4 : ℝ) * u1 ^ 2 + (-15 / 16 : ℝ) * u1 + u2) -
          (6 * u ^ 2 * (1 - u) ^ 2 - u * (1 - u))) =
        (100 * u1 ^ 2 - 31 * u1) + (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) := by
      simp only [u]; ring
    linarith
  have hu_lo : 0 ≤ u := by linarith
  have hu_hi : u ≤ 1 := by linarith
  have hu1_le_u : u1 ≤ u := by linarith
  have hu_sub_le_u1 : u - 3 / 4 ≤ u1 := by linarith
  by_cases h1 : u ≤ 31 / 200
  · have hq : 100 * u ^ 2 - 31 * u ≤ 100 * u1 ^ 2 - 31 * u1 := by
      have hid : (100 * u1 ^ 2 - 31 * u1) - (100 * u ^ 2 - 31 * u) =
          (u - u1) * (31 - 100 * (u + u1)) := by ring
      have hnonneg : 0 ≤ (u - u1) * (31 - 100 * (u + u1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hf1 : 0 ≤ (100 * u ^ 2 - 31 * u) + (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) := by
      have hid : (100 * u ^ 2 - 31 * u) + (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) =
          u * ((1 - 13 * u) ^ 2 + u ^ 2 * (23 - 96 * u)) := by ring
      rw [hid]
      exact mul_nonneg hu_lo (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith)))
    linarith
  · push Not at h1
    by_cases h3 : 181 / 200 ≤ u
    · have hq : 100 * (u - 3 / 4) ^ 2 - 31 * (u - 3 / 4) ≤ 100 * u1 ^ 2 - 31 * u1 := by
        have hid : (100 * u1 ^ 2 - 31 * u1) - (100 * (u - 3 / 4) ^ 2 - 31 * (u - 3 / 4)) =
            (u1 - (u - 3 / 4)) * (100 * (u1 + (u - 3 / 4)) - 31) := by ring
        have hnonneg : 0 ≤ (u1 - (u - 3 / 4)) * (100 * (u1 + (u - 3 / 4)) - 31) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hf3 : 0 ≤ (100 * (u - 3 / 4) ^ 2 - 31 * (u - 3 / 4)) +
          (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) := by
        set s : ℝ := 4 * (u - 3 / 4)
        set t : ℝ := 4 * (1 - u)
        have hs : 0 ≤ s := by dsimp [s]; linarith
        have ht : 0 ≤ t := by dsimp [t]; linarith
        have hid : (100 * (u - 3 / 4) ^ 2 - 31 * (u - 3 / 4)) +
            (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) =
            (960 * t ^ 4 + 2176 * s * t ^ 3 + 2080 * s ^ 2 * t ^ 2 +
              1088 * s ^ 3 * t + 128 * s ^ 4) / 256 := by
          dsimp [s, t]; ring
        rw [hid]
        positivity
      linarith
    · push Not at h3
      have hsq : (-961 / 400 : ℝ) ≤ 100 * u1 ^ 2 - 31 * u1 := by
        have : 0 ≤ (10 * u1 - 31 / 20) ^ 2 := sq_nonneg _
        linarith
      set t : ℝ := u - 1 / 2
      have hf2_id : (32 * u - 30 * u ^ 2 - 96 * u ^ 2 * (1 - u) ^ 2) - 961 / 400 =
          -96 * t ^ 4 + 18 * t ^ 2 + 2 * t + 39 / 400 := by
        dsimp [t]; ring
      have hf2 : 0 ≤ -96 * t ^ 4 + 18 * t ^ 2 + 2 * t + 39 / 400 := by
        by_cases ht0 : 0 ≤ t
        · have ht_hi : t ≤ 81 / 200 := by dsimp [t]; linarith
          have ht2 : t ^ 2 ≤ 3 / 16 := by nlinarith
          have hid : -96 * t ^ 4 + 18 * t ^ 2 + 2 * t + 39 / 400 =
              96 * t ^ 2 * (3 / 16 - t ^ 2) + 2 * t + 39 / 400 := by ring
          rw [hid]
          nlinarith [sq_nonneg t]
        · push Not at ht0
          by_cases ht1 : -1 / 4 ≤ t
          · have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
            have hid : -96 * t ^ 4 + 18 * t ^ 2 + 2 * t + 39 / 400 =
                96 * t ^ 2 * (1 / 16 - t ^ 2) + 12 * (t + 1 / 12) ^ 2 + 17 / 1200 := by ring
            rw [hid]
            nlinarith [sq_nonneg t, sq_nonneg (t + 1 / 12)]
          · push Not at ht1
            have ht_lo : -69 / 200 ≤ t := by dsimp [t]; linarith
            have ht2_lo : 1 / 16 ≤ t ^ 2 := by nlinarith
            have ht2_hi : t ^ 2 ≤ 1 / 8 := by nlinarith
            have hid : -96 * t ^ 4 + 18 * t ^ 2 + 2 * t + 39 / 400 =
                96 * (t ^ 2 - 1 / 16) * (1 / 8 - t ^ 2) + (339 / 400 + 2 * t) := by ring
            rw [hid]
            nlinarith
      linarith

private lemma integral_Ioo_beta_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) = beta a b := by
  have h1 := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF, ← ENNReal.toReal_eq_one_iff] at h1
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      0 ≤ (1 / beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_)
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos ha hb).le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (by linarith [hx.2]) _)
  have hint_eq : (∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 / beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1))).toReal =
      ∫ x in Ioo (0 : ℝ) 1, (1 / beta a b) * x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg (by fun_prop)]
  rw [hint_eq] at h1
  simp_rw [mul_assoc, integral_const_mul] at h1
  have hb_pos : 0 < beta a b := beta_pos ha hb
  have h2 : (1 / beta a b) * ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) = 1 := h1
  field_simp [hb_pos.ne'] at h2
  linarith

private lemma beta_moment_eval {y : ℝ} (hy : 0 < y) (k : ℕ) :
    ∫ x, (x * (1 - x)) ^ k ∂(betaMeasure y y) =
      beta (y + k) (y + k) / beta y y := by
  have hm : Measurable (betaPDF y y) := (measurable_betaPDFReal y y).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul
    hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, betaPDF]
  have hpdf_nonneg : ∀ x, 0 ≤ betaPDFReal y y x := by
    intro x
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 hy hy).le
    · simp [betaPDFReal, h]
  have hrew : (fun x => (ENNReal.ofReal (betaPDFReal y y x)).toReal * (x * (1 - x)) ^ k) =
      Set.indicator (Ioo (0 : ℝ) 1)
        (fun x => (1 / beta y y) * (x ^ (y + k - 1) * (1 - x) ^ (y + k - 1))) := by
    ext x
    rw [ENNReal.toReal_ofReal (hpdf_nonneg x)]
    by_cases hx : 0 < x ∧ x < 1
    · have hmem : x ∈ Ioo (0 : ℝ) 1 := hx
      rw [Set.indicator_of_mem hmem]
      unfold betaPDFReal
      rw [if_pos hx]
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      rw [mul_pow, ← Real.rpow_natCast x k, ← Real.rpow_natCast (1 - x) k]
      have hrx : x ^ (y - 1) * x ^ (k : ℝ) = x ^ (y + (k : ℝ) - 1) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      have hr1 : (1 - x) ^ (y - 1) * (1 - x) ^ (k : ℝ) = (1 - x) ^ (y + (k : ℝ) - 1) := by
        rw [← Real.rpow_add hx1]; congr 1; ring
      calc (1 / beta y y) * x ^ (y - 1) * (1 - x) ^ (y - 1) * (x ^ (k : ℝ) * (1 - x) ^ (k : ℝ))
        _ = (1 / beta y y) * ((x ^ (y - 1) * x ^ (k : ℝ)) *
            ((1 - x) ^ (y - 1) * (1 - x) ^ (k : ℝ))) := by ring
        _ = (1 / beta y y) * (x ^ (y + (k : ℝ) - 1) * (1 - x) ^ (y + (k : ℝ) - 1)) := by
          rw [hrx, hr1]
    · have hnot : x ∉ Ioo (0 : ℝ) 1 := hx
      rw [Set.indicator_of_notMem hnot]
      simp [betaPDFReal, hx]
  rw [hrew, integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_Ioo_beta_power (by positivity) (by positivity)]
  ring

private lemma beta_moment_ineq {y : ℝ} (hy : 0 < y) :
    ∫ x, x * (1 - x) ∂(betaMeasure y y) < 6 * ∫ x, x ^ 2 * (1 - x) ^ 2 ∂(betaMeasure y y) := by
  have hm1 : ∫ x, x * (1 - x) ∂(betaMeasure y y) = beta (y + 1) (y + 1) / beta y y := by
    simpa [pow_one] using beta_moment_eval hy 1
  have hm2 : ∫ x, x ^ 2 * (1 - x) ^ 2 ∂(betaMeasure y y) = beta (y + 2) (y + 2) / beta y y := by
    have h := beta_moment_eval hy 2
    simpa [mul_pow] using h
  rw [hm1, hm2]
  have hb0 : 0 < beta y y := beta_pos hy hy
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hb0]
  have hy1 : 0 < y + 1 := by linarith
  have h2y2 : 0 < 2 * y + 2 := by linarith
  have h2y3 : 0 < 2 * y + 3 := by linarith
  have hG1 : Real.Gamma (y + 2) = (y + 1) * Real.Gamma (y + 1) := by
    rw [show y + 2 = (y + 1) + 1 by ring, Real.Gamma_add_one hy1.ne']
  have hG2 : Real.Gamma (y + 2 + (y + 2)) =
      (2 * y + 3) * (2 * y + 2) * Real.Gamma (y + 1 + (y + 1)) := by
    have heq1 : y + 2 + (y + 2) = (2 * y + 3) + 1 := by ring
    have heq2 : (2 * y + 3 : ℝ) = (2 * y + 2) + 1 := by ring
    have heq3 : (2 * y + 2 : ℝ) = y + 1 + (y + 1) := by ring
    rw [heq1, Real.Gamma_add_one h2y3.ne', heq2, Real.Gamma_add_one h2y2.ne', ← heq3]
    ring
  have hG2_pos : 0 < Real.Gamma (y + 1 + (y + 1)) := Real.Gamma_pos_of_pos (by linarith)
  have hratio : beta (y + 2) (y + 2) =
      ((y + 1) / (2 * (2 * y + 3))) * beta (y + 1) (y + 1) := by
    unfold beta
    rw [hG1, hG2]
    field_simp [hG2_pos.ne', h2y2.ne', h2y3.ne']
  rw [hratio]
  have hb1 : 0 < beta (y + 1) (y + 1) := beta_pos hy1 hy1
  have hcoeff : (1 : ℝ) < 6 * ((y + 1) / (2 * (2 * y + 3))) := by
    rw [mul_div_assoc', one_lt_div (by linarith)]
    linarith
  nlinarith

/-! ### Part 2: Exact 1D and 2D calculus integrals -/

private lemma integral_abs_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 v) = Real.sqrt (2 * (v : ℝ) / Real.pi) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have heven : ∀ x : ℝ, gaussianPDFReal 0 v (-x) * |-x| = gaussianPDFReal 0 v x * |x| := by
    intro x
    simp [gaussianPDFReal]
  have hsplit : ∫ x : ℝ, gaussianPDFReal 0 v x * |x| =
      2 * ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x := by
    have h1 : ∫ x : ℝ, gaussianPDFReal 0 v x * |x| =
        (∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x * |x|) +
        (∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * |x|) := by
      have hint : Integrable (fun x : ℝ => gaussianPDFReal 0 v x * |x|) := by
        have hm := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
        have hnorm : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) := hm.norm
        rw [gaussianReal_of_var_ne_zero 0 hv,
          integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
            (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hnorm
        simpa [toReal_gaussianPDF, smul_eq_mul] using hnorm
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hneg : ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x * |x| =
        ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * |x| := by
      have h0 : ∫ x in Iic (0 : ℝ), gaussianPDFReal 0 v x * |x| =
          ∫ x in Iic (-(0 : ℝ)), gaussianPDFReal 0 v x * |x| := by simp
      rw [h0, ← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => heven x)
    have hpos : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * |x| =
        ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)])
    linarith
  rw [hsplit]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 v x * x =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (x * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) := by
    intro x
    simp only [gaussianPDFReal, sub_zero]
    ring
  simp_rw [hpdf, integral_const_mul]
  have hftc : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) = (v : ℝ) := by
    set F : ℝ → ℝ := fun x => -(v : ℝ) * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt F (x * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / (2 * (v : ℝ)))
          (-(2 * x) / (2 * (v : ℝ))) x := by
        simpa [pow_one] using ((hasDerivAt_pow 2 x).neg).div_const (2 * (v : ℝ))
      have h2 := (h1.exp).const_mul (-(v : ℝ))
      refine h2.congr_deriv ?_
      field_simp [hv_pos.ne']
    have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) (Ioi 0) := by
      have hm := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
      have hnorm : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) := hm.norm
      rw [gaussianReal_of_var_ne_zero 0 hv,
        integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
          (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hnorm
      have h3 : IntegrableOn (fun x : ℝ => gaussianPDFReal 0 v x * x) (Ioi 0) := by
        refine MeasureTheory.IntegrableOn.congr_fun (hnorm.integrableOn (s := Ioi 0)) ?_ measurableSet_Ioi
        intro x hx
        simp only [toReal_gaussianPDF, smul_eq_mul, abs_of_pos (Set.mem_Ioi.mp hx)]
      have h4 : IntegrableOn (fun x : ℝ => Real.sqrt (2 * Real.pi * (v : ℝ)) * (gaussianPDFReal 0 v x * x)) (Ioi 0) :=
        h3.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))
      refine MeasureTheory.IntegrableOn.congr_fun h4 ?_ measurableSet_Ioi
      intro x _
      dsimp only
      rw [hpdf, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    have htend : Tendsto F atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => -(x ^ 2) / (2 * (v : ℝ))) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hdiv : Tendsto (fun x : ℝ => x ^ 2 / (2 * (v : ℝ))) atTop atTop :=
          hsq.atTop_div_const (by positivity)
        have hneg : Tendsto (fun x : ℝ => -(x ^ 2 / (2 * (v : ℝ)))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hdiv
        simpa [neg_div] using hneg
      have hexp := Real.tendsto_exp_atBot.comp hpow
      simpa [F] using hexp.const_mul (-(v : ℝ))
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [F] using hres
  rw [hftc]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : (2 * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (v : ℝ))) ^ 2 =
      2 * (v : ℝ) / Real.pi := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne', hv_pos.ne']
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (v : ℝ))),
    hsq]

private noncomputable def G (u : ℝ) : ℝ :=
  Real.sqrt (u * (1 - u)) + Real.arcsin (Real.sqrt u)

private lemma G_zero : G 0 = 0 := by simp [G]

private lemma G_one : G 1 = Real.pi / 2 := by simp [G]

private lemma G_quarter : G (1 / 4) = Real.sqrt 3 / 4 + Real.pi / 6 := by
  unfold G
  have h1 : Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) = Real.sqrt 3 / 4 := by
    have : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [h1, h2, h3]

private lemma hasDerivAt_G {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt G (Real.sqrt ((1 - s) / s)) s := by
  have h1s : 0 < 1 - s := by linarith
  have hs1s : 0 < s * (1 - s) := mul_pos hs0 h1s
  have hd1 : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t)))
      ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s)))) s := by
    have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * s) s := by
      have h := (hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
      exact h.congr_deriv (by simp; ring)
    exact (hpoly.sqrt hs1s.ne').congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => Real.arcsin (Real.sqrt t))
      (1 / (2 * Real.sqrt (s * (1 - s)))) s := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
      simpa using (hasDerivAt_id s).sqrt hs0.ne'
    have hsq_lt : Real.sqrt s < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hasin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt s) ^ 2)) (Real.sqrt s) :=
      Real.hasDerivAt_arcsin (by linarith) (by linarith)
    have hcomp := hasin.comp s hsq
    refine hcomp.congr_deriv ?_
    rw [Real.sq_sqrt hs0.le, Real.sqrt_mul hs0.le]
    ring
  have hsum : HasDerivAt G
      ((1 - 2 * s) / (2 * Real.sqrt (s * (1 - s))) + 1 / (2 * Real.sqrt (s * (1 - s)))) s :=
    hd1.add hd2
  refine hsum.congr_deriv ?_
  rw [Real.sqrt_mul hs0.le, Real.sqrt_div h1s.le]
  have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
  have h1s_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr h1s).ne'
  have hsq1s : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1s.le
  field_simp [hs_ne, h1s_ne]
  nlinarith

private lemma integrableOn_sqrt_one_sub_div {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun s : ℝ => Real.sqrt ((1 - s) / s)) (Ioo 0 a) := by
  have hint_rpow : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 a := by
    apply intervalIntegral.intervalIntegrable_rpow'
    norm_num
  have hint_dom : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha0.le).mp hint_rpow
  have hmeas : Measurable (fun s : ℝ => Real.sqrt ((1 - s) / s)) :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.sub measurable_id).div measurable_id)
  refine hint_dom.mono' hmeas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => ?_)
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 ha1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by linarith),
    Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hle : Real.sqrt (1 - s) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg s)]

private lemma integral_Ioo_sqrt_one_sub_div {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ s in Ioo (0 : ℝ) a, Real.sqrt ((1 - s) / s) = G a := by
  have hint : IntervalIntegrable (fun s : ℝ => Real.sqrt ((1 - s) / s)) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha0.le).mpr (integrableOn_sqrt_one_sub_div ha0 ha1)
  have hcont : Continuous G := by
    unfold G; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha0
    (fun s hs => hasDerivAt_G hs.1 (lt_of_lt_of_le hs.2 ha1)) hint
    ((hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    ((hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  rw [G_zero, sub_zero, intervalIntegral.integral_of_le ha0.le, integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

private noncomputable def K (s t : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    (Real.sqrt ((1 - s) / s) + Real.sqrt ((1 - t) / t) - Real.sqrt |1 / s - 1 / t|)

private lemma K_nonneg {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ K s t := by
  unfold K
  refine mul_nonneg (by positivity) ?_
  have hle : |1 / s - 1 / t| ≤ (1 - s) / s + (1 - t) / t := by
    rcases le_total s t with hst | hts
    · have hdiff : 0 ≤ 1 / s - 1 / t :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hs0 hst)
      rw [abs_of_nonneg hdiff]
      have h1 : (1 - s) / s = 1 / s - 1 := by field_simp [hs0.ne']
      have h2 : (1 - t) / t = 1 / t - 1 := by field_simp [ht0.ne']
      have h3 : 1 ≤ 1 / t := one_le_one_div ht0 ht1.le
      linarith
    · have hdiff : 1 / s - 1 / t ≤ 0 :=
        sub_nonpos.mpr (one_div_le_one_div_of_le ht0 hts)
      rw [abs_of_nonpos hdiff]
      have h1 : (1 - s) / s = 1 / s - 1 := by field_simp [hs0.ne']
      have h2 : (1 - t) / t = 1 / t - 1 := by field_simp [ht0.ne']
      have h3 : 1 ≤ 1 / s := one_le_one_div hs0 hs1.le
      linarith
  have hsq : Real.sqrt |1 / s - 1 / t| ≤ Real.sqrt ((1 - s) / s) + Real.sqrt ((1 - t) / t) := by
    have h1 : Real.sqrt |1 / s - 1 / t| ≤ Real.sqrt ((1 - s) / s + (1 - t) / t) :=
      Real.sqrt_le_sqrt hle
    have h2 : Real.sqrt ((1 - s) / s + (1 - t) / t) ≤
        Real.sqrt ((1 - s) / s) + Real.sqrt ((1 - t) / t) := by
      have ha : 0 ≤ (1 - s) / s := div_nonneg (by linarith) hs0.le
      have hb : 0 ≤ (1 - t) / t := div_nonneg (by linarith) ht0.le
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      apply Real.sqrt_le_sqrt
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg ((1 - s) / s), Real.sqrt_nonneg ((1 - t) / t)]
    linarith
  linarith

private lemma K_le_sum {s t : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1) (_ht0 : 0 < t) (_ht1 : t < 1) :
    K s t ≤ (1 / (4 * Real.pi)) * (Real.sqrt ((1 - s) / s) + Real.sqrt ((1 - t) / t)) := by
  unfold K
  have hpi : (0 : ℝ) ≤ 1 / (4 * Real.pi) := by positivity
  nlinarith [Real.sqrt_nonneg |1 / s - 1 / t|]

private lemma integrableOn_K {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2) (Ioo 0 a ×ˢ Ioo 0 a) := by
  have h1d := integrableOn_sqrt_one_sub_div ha0 ha1
  have hdom : IntegrableOn (fun p : ℝ × ℝ =>
      (1 / (4 * Real.pi)) * (Real.sqrt ((1 - p.1) / p.1) + Real.sqrt ((1 - p.2) / p.2)))
      (Ioo 0 a ×ˢ Ioo 0 a) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hleft : Integrable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.1) / p.1))
        ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
      simpa using h1d.mul_prod (integrable_const (1 : ℝ))
    have hright : Integrable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.2) / p.2))
        ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod h1d
    exact (hleft.add hright).const_mul _
  have hKm : Measurable (fun p : ℝ × ℝ => K p.1 p.2) := by
    unfold K
    have hm1 : Measurable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.1) / p.1)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_const.sub measurable_fst).div measurable_fst)
    have hm2 : Measurable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.2) / p.2)) :=
      Real.continuous_sqrt.measurable.comp ((measurable_const.sub measurable_snd).div measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ => Real.sqrt |1 / p.1 - 1 / p.2|) :=
      Real.continuous_sqrt.measurable.comp
        (((measurable_const.div measurable_fst).sub (measurable_const.div measurable_snd)).abs)
    exact measurable_const.mul ((hm1.add hm2).sub hm3)
  refine hdom.mono' hKm.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_)
  rw [Real.norm_of_nonneg (K_nonneg hp.1.1 (lt_of_lt_of_le hp.1.2 ha1)
    hp.2.1 (lt_of_lt_of_le hp.2.2 ha1))]
  exact K_le_sum hp.1.1 (lt_of_lt_of_le hp.1.2 ha1) hp.2.1 (lt_of_lt_of_le hp.2.2 ha1)

private lemma integral_Ioo_sqrt_inv_sub {t : ℝ} (ht0 : 0 < t) :
    ∫ s in Ioo (0 : ℝ) t, Real.sqrt (1 / s - 1 / t) = (Real.pi / 2) * Real.sqrt t := by
  have hsub : ∫ s in Ioo (0 : ℝ) t, Real.sqrt (1 / s - 1 / t) =
      ∫ u in Ioo (0 : ℝ) 1, t * Real.sqrt (1 / (t * u) - 1 / t) := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun s => Real.sqrt (1 / s - 1 / t)) ht0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ht0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
    rw [integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  rw [hsub]
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
      t * Real.sqrt (1 / (t * u) - 1 / t) = Real.sqrt t * Real.sqrt ((1 - u) / u) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hrew : 1 / (t * u) - 1 / t = (1 / t) * ((1 - u) / u) := by
      field_simp [ht0.ne', hu0.ne']
    rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
    have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have htsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    calc t * (1 / Real.sqrt t * Real.sqrt ((1 - u) / u))
      _ = (Real.sqrt t * Real.sqrt t) * (1 / Real.sqrt t * Real.sqrt ((1 - u) / u)) := by rw [htsq]
      _ = Real.sqrt t * Real.sqrt ((1 - u) / u) := by field_simp [ht_ne]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_Ioo_sqrt_one_sub_div zero_lt_one le_rfl, G_one]
  ring

private lemma integral_Ioo_sqrt_pow {a : ℝ} (ha0 : 0 < a) :
    ∫ t in Ioo (0 : ℝ) a, Real.sqrt t = (2 / 3) * a * Real.sqrt a := by
  have hint : IntervalIntegrable (fun t : ℝ => Real.sqrt t) volume 0 a :=
    Real.continuous_sqrt.intervalIntegrable 0 a
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) a,
      HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x * Real.sqrt x) (Real.sqrt t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1 : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x) (2 / 3) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa using (hasDerivAt_id t).sqrt ht0.ne'
    refine (h1.mul h2).congr_deriv ?_
    have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have htsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [ht_ne]
    nlinarith
  have hcont : Continuous (fun x : ℝ => (2 / 3 : ℝ) * x * Real.sqrt x) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha0 hderiv hint
    ((hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    ((hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  simp only [mul_zero, Real.sqrt_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_of_le ha0.le, integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

private lemma integral_prod_K {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ p in Ioo (0 : ℝ) a ×ˢ Ioo (0 : ℝ) a, K p.1 p.2 =
      (1 / (4 * Real.pi)) * (2 * a * G a - (2 * Real.pi / 3) * a * Real.sqrt a) := by
  have hKint := integrableOn_K ha0 ha1
  have h1d := integrableOn_sqrt_one_sub_div ha0 ha1
  have hleft : Integrable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.1) / p.1))
      ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
    simpa using h1d.mul_prod (integrable_const (1 : ℝ))
  have hright : Integrable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.2) / p.2))
      ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod h1d
  have hlr : Integrable (fun p : ℝ × ℝ => Real.sqrt ((1 - p.1) / p.1) + Real.sqrt ((1 - p.2) / p.2))
      ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := hleft.add hright
  have hdiff_int : Integrable (fun p : ℝ × ℝ => Real.sqrt |1 / p.1 - 1 / p.2|)
      ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
    have hK' : Integrable (fun p : ℝ × ℝ => K p.1 p.2)
        ((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hKint
    have hcomb := hlr.sub (hK'.const_mul (4 * Real.pi))
    refine hcomb.congr (ae_of_all _ fun p => ?_)
    dsimp only [Pi.sub_apply]
    unfold K
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp_rw [K, integral_const_mul]
  rw [integral_sub hlr hdiff_int, integral_add hleft hright]
  have hI1 : ∫ p : ℝ × ℝ, Real.sqrt ((1 - p.1) / p.1)
      ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) = a * G a := by
    rw [integral_prod _ hleft]
    simp_rw [integral_const, smul_eq_mul]
    rw [integral_const_mul, integral_Ioo_sqrt_one_sub_div ha0 ha1]
    simp [Real.volume_real_Ioo_of_le ha0.le]
  have hI2 : ∫ p : ℝ × ℝ, Real.sqrt ((1 - p.2) / p.2)
      ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) = a * G a := by
    rw [integral_prod _ hright]
    simp_rw [integral_const, integral_Ioo_sqrt_one_sub_div ha0 ha1, smul_eq_mul]
    simp [Real.volume_real_Ioo_of_le ha0.le]
  have hI3 : ∫ p : ℝ × ℝ, Real.sqrt |1 / p.1 - 1 / p.2|
      ∂((volume.restrict (Ioo 0 a)).prod (volume.restrict (Ioo 0 a))) =
      (2 * Real.pi / 3) * a * Real.sqrt a := by
    set μ := (volume.restrict (Ioo (0 : ℝ) a)).prod (volume.restrict (Ioo (0 : ℝ) a))
    set T1 : Set (ℝ × ℝ) := {p | p.1 < p.2}
    set T2 : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hT1m : MeasurableSet T1 := measurableSet_lt measurable_fst measurable_snd
    have hT2m : MeasurableSet T2 := measurableSet_lt measurable_snd measurable_fst
    have hdiag : μ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hm]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hm) |>.mpr ?_
      refine ae_of_all _ fun s => ?_
      have : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} := by ext t; simp [eq_comm]
      dsimp only [Pi.zero_apply]
      rw [this, Measure.restrict_apply (measurableSet_singleton s)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton s)
    have hsplit_ae : (T1 ∪ T2 : Set (ℝ × ℝ)) =ᵐ[μ] univ := by
      rw [ae_eq_univ]
      have hsub : (T1 ∪ T2)ᶜ ⊆ {p : ℝ × ℝ | p.1 = p.2} := by
        intro p hp
        simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, T1, T2] at hp
        exact le_antisymm hp.2 hp.1
      exact measure_mono_null hsub hdiag
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (show p.1 < p.2 from h1) (show p.2 < p.1 from h2)
    have htot : ∫ p, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ =
        (∫ p in T1, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ) +
        (∫ p in T2, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ) := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hsplit_ae,
        setIntegral_union hdisj hT2m hdiff_int.integrableOn hdiff_int.integrableOn]
    have hsym : ∫ p in T2, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ =
        ∫ p in T1, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ := by
      have hmp : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
      have hpre : Prod.swap ⁻¹' T1 = T2 := by ext p; rfl
      rw [← hpre, ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]
      refine setIntegral_congr_fun hT1m fun p _ => ?_
      simp [abs_sub_comm]
    rw [htot, hsym, ← two_mul]
    have hT1_eval : ∫ p in T1, Real.sqrt |1 / p.1 - 1 / p.2| ∂μ =
        (Real.pi / 3) * a * Real.sqrt a := by
      rw [← integral_indicator hT1m, integral_prod_symm _ (hdiff_int.indicator hT1m)]
      have hinner : ∀ t ∈ Ioo (0 : ℝ) a,
          (∫ s in Ioo (0 : ℝ) a, T1.indicator (fun p : ℝ × ℝ => Real.sqrt |1 / p.1 - 1 / p.2|) (s, t)) =
          (Real.pi / 2) * Real.sqrt t := by
        intro t ht
        have hind : Set.EqOn
            (fun s => T1.indicator (fun p : ℝ × ℝ => Real.sqrt |1 / p.1 - 1 / p.2|) (s, t))
            (Set.indicator (Ioo (0 : ℝ) t) (fun s => Real.sqrt (1 / s - 1 / t))) (Ioo 0 a) := by
          intro s hs
          simp only [Set.indicator, T1, mem_ofPred_eq, mem_Ioo]
          by_cases hst : s < t
          · rw [if_pos hst, if_pos ⟨hs.1, hst⟩, abs_of_nonneg]
            rw [sub_nonneg]; exact one_div_le_one_div_of_le hs.1 hst.le
          · rw [if_neg hst, if_neg (fun h => hst h.2)]
        rw [setIntegral_congr_fun measurableSet_Ioo hind,
          setIntegral_indicator measurableSet_Ioo,
          Ioo_inter_Ioo, max_self, min_eq_right ht.2.le,
          integral_Ioo_sqrt_inv_sub ht.1]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
        integral_Ioo_sqrt_pow ha0]
      ring
    rw [hT1_eval]; ring
  rw [hI1, hI2, hI3]
  ring

/-! ### Part 3: Lévy-Ciesielski construction of Brownian motion -/

private abbrev Idx := ℕ × Option (ℕ × ℕ)
private abbrev Ω0 := Idx → ℝ

private noncomputable def P0 : Measure Ω0 :=
  Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

private instance : IsProbabilityMeasure P0 := by
  unfold P0; infer_instance

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

private lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  have : min 1 x = x := min_eq_right (by linarith)
  rw [this, max_eq_left hx]

private lemma clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [min_eq_left hx, max_eq_right zero_le_one]

private lemma clamp01_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx1, max_eq_right hx0]

private lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

private lemma sum_clamp01_eq {M : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) :
    ∑ m ∈ Finset.range M, clamp01 (t - m) = t := by
  induction M generalizing t with
  | zero =>
    have : t = 0 := le_antisymm (by simpa using htM) ht0
    simp [this]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t ≤ M
    · rw [clamp01_eq_zero (by linarith), add_zero]
      exact ih ht0 h
    · push Not at h
      have hM : clamp01 (t - M) = t - M := clamp01_eq_self (by linarith) (by push_cast at htM; linarith)
      have hprev : ∑ m ∈ Finset.range M, clamp01 (t - m) = M := by
        have h1 : ∀ m ∈ Finset.range M, clamp01 (t - m) = 1 := by
          intro m hm
          have hm' : (m : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hm
          exact clamp01_eq_one (by linarith)
        rw [Finset.sum_congr rfl h1]
        simp
      rw [hM, hprev]
      ring

private lemma sum_min_clamp01_eq {M : ℕ} {s t : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M)
    (ht0 : 0 ≤ t) (_htM : t ≤ M) :
    ∑ m ∈ Finset.range M, min (clamp01 (s - m)) (clamp01 (t - m)) = min s t := by
  have hmono : ∀ m : ℕ, min (clamp01 (s - m)) (clamp01 (t - m)) = clamp01 (min s t - m) := by
    intro m
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, min_eq_left]
      unfold clamp01
      exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
    · rw [min_eq_right hts, min_eq_right]
      unfold clamp01
      exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
  simp_rw [hmono]
  exact sum_clamp01_eq (le_min hs0 ht0) (min_le_of_left_le hsM)

private def cellLen (a b u : ℝ) : ℝ := max 0 (min b u - a)

private lemma cellLen_nonneg (a b u : ℝ) : 0 ≤ cellLen a b u := le_max_left _ _

private lemma cellLen_le {a b u : ℝ} (hab : a ≤ b) : cellLen a b u ≤ b - a :=
  max_le (by linarith) (by linarith [min_le_left b u])

private lemma cellLen_eq_zero_of_le {a b u : ℝ} (hu : u ≤ a) : cellLen a b u = 0 := by
  unfold cellLen
  exact max_eq_left (by linarith [min_le_right b u])

private lemma cellLen_eq_sub_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    cellLen a b u = b - a := by
  unfold cellLen
  rw [min_eq_left hu, max_eq_right (by linarith)]

private lemma cellLen_split {a m b u : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    cellLen a b u = cellLen a m u + cellLen m b u := by
  unfold cellLen
  by_cases h1 : u ≤ a
  · have hbm : min b u = u := min_eq_right (by linarith)
    have hmm : min m u = u := min_eq_right (by linarith)
    rw [hbm, hmm, max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · push Not at h1
    by_cases h2 : u ≤ m
    · have hbm : min b u = u := min_eq_right (by linarith)
      have hmm : min m u = u := min_eq_right h2
      rw [hbm, hmm, max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    · push Not at h2
      by_cases h3 : u ≤ b
      · have hbm : min b u = u := min_eq_right h3
        have hmm : min m u = m := min_eq_left h2.le
        rw [hbm, hmm, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · push Not at h3
        have hbm : min b u = b := min_eq_left h3.le
        have hmm : min m u = m := min_eq_left (by linarith)
        rw [hbm, hmm, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring

private lemma continuous_cellLen (a b : ℝ) : Continuous (cellLen a b) := by
  unfold cellLen; fun_prop

private noncomputable def tent (n k : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt 2) ^ n *
    (cellLen ((k : ℝ) / 2 ^ n) ((2 * k + 1 : ℝ) / 2 ^ (n + 1)) u -
     cellLen ((2 * k + 1 : ℝ) / 2 ^ (n + 1)) ((k + 1 : ℝ) / 2 ^ n) u)

private lemma continuous_tent (n k : ℕ) : Continuous (tent n k) := by
  unfold tent
  exact continuous_const.mul ((continuous_cellLen _ _).sub (continuous_cellLen _ _))

private lemma tent_eq_zero_of_le (n k : ℕ) {u : ℝ} (hu : u ≤ (k : ℝ) / 2 ^ n) :
    tent n k u = 0 := by
  unfold tent
  have hle : (k : ℝ) / 2 ^ n ≤ (2 * k + 1 : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]; field_simp; linarith
  rw [cellLen_eq_zero_of_le hu, cellLen_eq_zero_of_le (hu.trans hle), sub_self, mul_zero]

private lemma tent_eq_zero_of_ge (n k : ℕ) {u : ℝ} (hu : (k + 1 : ℝ) / 2 ^ n ≤ u) :
    tent n k u = 0 := by
  unfold tent
  have h1 : (k : ℝ) / 2 ^ n ≤ (2 * k + 1 : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]; field_simp; linarith
  have h2 : (2 * k + 1 : ℝ) / 2 ^ (n + 1) ≤ (k + 1 : ℝ) / 2 ^ n := by
    rw [pow_succ]; field_simp; linarith
  rw [cellLen_eq_sub_of_ge h1 (h2.trans hu), cellLen_eq_sub_of_ge h2 hu]
  have hdiff : ((2 * k + 1 : ℝ) / 2 ^ (n + 1) - (k : ℝ) / 2 ^ n) -
      ((k + 1 : ℝ) / 2 ^ n - (2 * k + 1 : ℝ) / 2 ^ (n + 1)) = 0 := by
    rw [pow_succ]; field_simp; ring
  rw [hdiff, mul_zero]

private lemma abs_tent_le (n k : ℕ) (u : ℝ) :
    |tent n k u| ≤ (1 / 2) * (1 / Real.sqrt 2) ^ n := by
  unfold tent
  have h1 : (k : ℝ) / 2 ^ n ≤ (2 * k + 1 : ℝ) / 2 ^ (n + 1) := by
    rw [pow_succ]; field_simp; linarith
  have h2 : (2 * k + 1 : ℝ) / 2 ^ (n + 1) ≤ (k + 1 : ℝ) / 2 ^ n := by
    rw [pow_succ]; field_simp; linarith
  set aL := cellLen ((k : ℝ) / 2 ^ n) ((2 * k + 1 : ℝ) / 2 ^ (n + 1)) u
  set aR := cellLen ((2 * k + 1 : ℝ) / 2 ^ (n + 1)) ((k + 1 : ℝ) / 2 ^ n) u
  have haL0 : 0 ≤ aL := cellLen_nonneg _ _ _
  have haR0 : 0 ≤ aR := cellLen_nonneg _ _ _
  have haL1 : aL ≤ 1 / 2 ^ (n + 1) := by
    have := cellLen_le (u := u) h1
    have heq : (2 * k + 1 : ℝ) / 2 ^ (n + 1) - (k : ℝ) / 2 ^ n = 1 / 2 ^ (n + 1) := by
      rw [pow_succ]; field_simp; ring
    linarith
  have haR1 : aR ≤ 1 / 2 ^ (n + 1) := by
    have := cellLen_le (u := u) h2
    have heq : (k + 1 : ℝ) / 2 ^ n - (2 * k + 1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ (n + 1) := by
      rw [pow_succ]; field_simp; ring
    linarith
  have hdiff : |aL - aR| ≤ 1 / 2 ^ (n + 1) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg 2) n)]
  have hpow : (Real.sqrt 2) ^ n * (1 / 2 ^ (n + 1) : ℝ) = (1 / 2) * (1 / Real.sqrt 2) ^ n := by
    have h2eq : (2 : ℝ) ^ n = (Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    have hsq_ne : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [pow_succ, one_div_pow, h2eq]
    field_simp [hsq_ne]
  calc (Real.sqrt 2) ^ n * |aL - aR|
    _ ≤ (Real.sqrt 2) ^ n * (1 / 2 ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hdiff (pow_nonneg (Real.sqrt_nonneg 2) n)
    _ = (1 / 2) * (1 / Real.sqrt 2) ^ n := hpow

private lemma abs_sum_tent_le (n : ℕ) (c : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ k < 2 ^ n, |c k| ≤ B) (u : ℝ) :
    |∑ k ∈ Finset.range (2 ^ n), c k * tent n k u| ≤
      B * ((1 / 2) * (1 / Real.sqrt 2) ^ n) := by
  by_cases hne : ∃ k ∈ Finset.range (2 ^ n), tent n k u ≠ 0
  · obtain ⟨k0, hk0_mem, hk0_ne⟩ := hne
    have hlo : (k0 : ℝ) / 2 ^ n < u := by
      by_contra h; push Not at h; exact hk0_ne (tent_eq_zero_of_le n k0 h)
    have hhi : u < (k0 + 1 : ℝ) / 2 ^ n := by
      by_contra h; push Not at h; exact hk0_ne (tent_eq_zero_of_ge n k0 h)
    have hsingle : ∑ k ∈ Finset.range (2 ^ n), c k * tent n k u = c k0 * tent n k0 u := by
      refine Finset.sum_eq_single k0 (fun k _ hkne => ?_) (fun h => absurd hk0_mem h)
      have hzero : tent n k u = 0 := by
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hk1 : (k + 1 : ℝ) ≤ k0 := by exact_mod_cast hlt
          have : (k + 1 : ℝ) / 2 ^ n ≤ (k0 : ℝ) / 2 ^ n :=
            div_le_div_of_nonneg_right hk1 (by positivity)
          exact tent_eq_zero_of_ge n k (this.trans hlo.le)
        · have hk1 : (k0 + 1 : ℝ) ≤ k := by exact_mod_cast hgt
          have : (k0 + 1 : ℝ) / 2 ^ n ≤ (k : ℝ) / 2 ^ n :=
            div_le_div_of_nonneg_right hk1 (by positivity)
          exact tent_eq_zero_of_le n k (hhi.le.trans this)
      rw [hzero, mul_zero]
    rw [hsingle, abs_mul]
    exact mul_le_mul (hc k0 (Finset.mem_range.mp hk0_mem)) (abs_tent_le n k0 u)
      (abs_nonneg _) hB
  · push Not at hne
    have hzero : ∑ k ∈ Finset.range (2 ^ n), c k * tent n k u = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hne k hk, mul_zero]
    rw [hzero, abs_zero]
    positivity

private noncomputable def S_dyadic (N : ℕ) (u v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ N),
    (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u *
      cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v

private lemma S_dyadic_zero {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    S_dyadic 0 u v = u * v := by
  unfold S_dyadic cellLen
  simp [min_eq_right hu1, min_eq_right hv1, max_eq_right hu0, max_eq_right hv0]

private lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma S_dyadic_succ_sub (N : ℕ) (u v : ℝ) :
    S_dyadic (N + 1) u v - S_dyadic N u v =
      ∑ k ∈ Finset.range (2 ^ N), tent N k u * tent N k v := by
  unfold S_dyadic
  have hsplit_sum :
      ∑ j ∈ Finset.range (2 ^ (N + 1)),
        (2 : ℝ) ^ (N + 1) * cellLen ((j : ℝ) / 2 ^ (N + 1)) ((j + 1 : ℝ) / 2 ^ (N + 1)) u *
          cellLen ((j : ℝ) / 2 ^ (N + 1)) ((j + 1 : ℝ) / 2 ^ (N + 1)) v =
      ∑ k ∈ Finset.range (2 ^ N),
        ((2 : ℝ) ^ (N + 1) * cellLen ((2 * k : ℝ) / 2 ^ (N + 1)) ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) u *
            cellLen ((2 * k : ℝ) / 2 ^ (N + 1)) ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) v +
         (2 : ℝ) ^ (N + 1) * cellLen ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) ((2 * k + 2 : ℝ) / 2 ^ (N + 1)) u *
            cellLen ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) ((2 * k + 2 : ℝ) / 2 ^ (N + 1)) v) := by
    rw [pow_succ', sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring_nf
  rw [hsplit_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hL : (2 * k : ℝ) / 2 ^ (N + 1) = (k : ℝ) / 2 ^ N := by rw [pow_succ]; field_simp
  have hR : (2 * k + 2 : ℝ) / 2 ^ (N + 1) = (k + 1 : ℝ) / 2 ^ N := by rw [pow_succ]; field_simp
  have h1 : (k : ℝ) / 2 ^ N ≤ (2 * k + 1 : ℝ) / 2 ^ (N + 1) := by rw [pow_succ]; field_simp; linarith
  have h2 : (2 * k + 1 : ℝ) / 2 ^ (N + 1) ≤ (k + 1 : ℝ) / 2 ^ N := by rw [pow_succ]; field_simp; linarith
  rw [hL, hR, cellLen_split h1 h2, cellLen_split h1 h2]
  unfold tent
  have hsq : (Real.sqrt 2) ^ N * (Real.sqrt 2) ^ N = (2 : ℝ) ^ N := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [pow_succ]
  set aL := cellLen ((k : ℝ) / 2 ^ N) ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) u
  set aR := cellLen ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) ((k + 1 : ℝ) / 2 ^ N) u
  set bL := cellLen ((k : ℝ) / 2 ^ N) ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) v
  set bR := cellLen ((2 * k + 1 : ℝ) / 2 ^ (N + 1)) ((k + 1 : ℝ) / 2 ^ N) v
  calc (2 : ℝ) ^ N * 2 * aL * bL + (2 : ℝ) ^ N * 2 * aR * bR -
        (2 : ℝ) ^ N * (aL + aR) * (bL + bR)
    _ = (2 : ℝ) ^ N * ((aL - aR) * (bL - bR)) := by ring
    _ = ((Real.sqrt 2) ^ N * (Real.sqrt 2) ^ N) * ((aL - aR) * (bL - bR)) := by rw [hsq]
    _ = (Real.sqrt 2) ^ N * (aL - aR) * ((Real.sqrt 2) ^ N * (bL - bR)) := by ring

private lemma S_dyadic_eq_sum (N : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    S_dyadic N u v = u * v + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), tent n k u * tent n k v := by
  induction N with
  | zero => simp [S_dyadic_zero hu0 hu1 hv0 hv1]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← S_dyadic_succ_sub]
    ring

private lemma sum_cellLen_eq (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ k ∈ Finset.range (2 ^ N), cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u = u := by
  have hgen : ∀ m : ℕ, m ≤ 2 ^ N →
      ∑ k ∈ Finset.range m, cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u =
        cellLen 0 ((m : ℝ) / 2 ^ N) u := by
    intro m hm
    induction m with
    | zero => simp [cellLen]
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm (Nat.le_of_succ_le hm)]
      have h1 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ N := by positivity
      have h2 : (m : ℝ) / 2 ^ N ≤ ((m : ℝ) + 1) / 2 ^ N :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [← cellLen_split h1 h2]
      push_cast; rfl
  rw [hgen (2 ^ N) le_rfl]
  simp only [Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0)),
    cellLen, sub_zero, min_eq_right hu1, max_eq_right hu0]

private lemma S_dyadic_sub_min_bounds (N : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ min u v - S_dyadic N u v ∧ min u v - S_dyadic N u v ≤ 1 / 2 ^ N := by
  wlog huv : u ≤ v generalizing u v
  · have hcomm : S_dyadic N u v = S_dyadic N v u := by
      unfold S_dyadic; refine Finset.sum_congr rfl fun k _ => by ring
    rw [min_comm, hcomm]
    exact this hv0 hv1 hu0 hu1 (le_of_not_ge huv)
  have hdiff_eq : min u v - S_dyadic N u v =
      ∑ k ∈ Finset.range (2 ^ N),
        (cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u -
          (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u *
            cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v) := by
    rw [min_eq_left huv, Finset.sum_sub_distrib, sum_cellLen_eq N hu0 hu1]
    rfl
  rw [hdiff_eq]
  have hterm : ∀ k ∈ Finset.range (2 ^ N),
      0 ≤ cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u -
        (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u *
          cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v := by
    intro k _
    have hab : (k : ℝ) / 2 ^ N ≤ (k + 1 : ℝ) / 2 ^ N :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hcv : cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v ≤ 1 / 2 ^ N := by
      have := cellLen_le (u := v) hab
      have heq : (k + 1 : ℝ) / 2 ^ N - (k : ℝ) / 2 ^ N = 1 / 2 ^ N := by field_simp; ring
      linarith
    have hmul : (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hcv (by positivity : (0 : ℝ) ≤ 2 ^ N)
      have h2 : (2 : ℝ) ^ N * (1 / 2 ^ N) = 1 := by field_simp
      linarith
    have hcu := cellLen_nonneg ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u
    nlinarith
  constructor
  · exact Finset.sum_nonneg hterm
  · by_cases hne : ∃ k ∈ Finset.range (2 ^ N),
        cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u -
          (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u *
            cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v ≠ 0
    · obtain ⟨k0, hk0_mem, hk0_ne⟩ := hne
      have hlo : (k0 : ℝ) / 2 ^ N < u := by
        by_contra h; push Not at h
        exact hk0_ne (by rw [cellLen_eq_zero_of_le h]; ring)
      have hhi : u < (k0 + 1 : ℝ) / 2 ^ N := by
        by_contra h; push Not at h
        have hab : (k0 : ℝ) / 2 ^ N ≤ (k0 + 1 : ℝ) / 2 ^ N :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hcv : cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) v = 1 / 2 ^ N := by
          rw [cellLen_eq_sub_of_ge hab (h.trans huv)]; field_simp; ring
        exact hk0_ne (by rw [hcv]; field_simp; ring)
      have hsingle :
          ∑ k ∈ Finset.range (2 ^ N),
            (cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u -
              (2 : ℝ) ^ N * cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) u *
                cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v) =
          cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) u -
            (2 : ℝ) ^ N * cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) u *
              cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) v := by
        refine Finset.sum_eq_single k0 (fun k _ hkne => ?_) (fun h => absurd hk0_mem h)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hk1 : (k + 1 : ℝ) ≤ k0 := by exact_mod_cast hlt
          have hle : (k + 1 : ℝ) / 2 ^ N ≤ u :=
            (div_le_div_of_nonneg_right hk1 (by positivity)).trans hlo.le
          have hab : (k : ℝ) / 2 ^ N ≤ (k + 1 : ℝ) / 2 ^ N :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hcv : cellLen ((k : ℝ) / 2 ^ N) ((k + 1 : ℝ) / 2 ^ N) v = 1 / 2 ^ N := by
            rw [cellLen_eq_sub_of_ge hab (hle.trans huv)]; field_simp; ring
          rw [hcv]; field_simp; ring
        · have hk1 : (k0 + 1 : ℝ) ≤ k := by exact_mod_cast hgt
          have hle : u ≤ (k : ℝ) / 2 ^ N :=
            hhi.le.trans (div_le_div_of_nonneg_right hk1 (by positivity))
          rw [cellLen_eq_zero_of_le hle]; ring
      rw [hsingle]
      have hab : (k0 : ℝ) / 2 ^ N ≤ (k0 + 1 : ℝ) / 2 ^ N :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hcu : cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) u ≤ 1 / 2 ^ N := by
        have := cellLen_le (u := u) hab
        have heq : (k0 + 1 : ℝ) / 2 ^ N - (k0 : ℝ) / 2 ^ N = 1 / 2 ^ N := by field_simp; ring
        linarith
      have hprod_nn : 0 ≤ (2 : ℝ) ^ N * cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) u *
          cellLen ((k0 : ℝ) / 2 ^ N) ((k0 + 1 : ℝ) / 2 ^ N) v :=
        mul_nonneg (mul_nonneg (by positivity) (cellLen_nonneg _ _ _)) (cellLen_nonneg _ _ _)
      linarith
    · push Not at hne
      rw [Finset.sum_eq_zero hne]
      positivity

private def Ωgood : Set Ω0 :=
  {ω : Ω0 | ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < 2 ^ n, |ω (m, some (n, k))| ≤ (n : ℝ) + m + 1}

private lemma measurableSet_Ωgood : MeasurableSet Ωgood := by
  have heq : Ωgood =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ k : ℕ, ⋂ (_ : k < 2 ^ n),
        {ω : Ω0 | |ω (m, some (n, k))| ≤ (n : ℝ) + m + 1} := by
    ext ω; simp [Ωgood]
  rw [heq]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_pi_apply _).abs measurable_const

private lemma gaussianReal_tail_le (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r < |x|} ≤ ENNReal.ofReal (2 * Real.exp (1 / 2 - r)) := by
  have hpos : gaussianReal 0 1 {x : ℝ | r < x} ≤ ENNReal.ofReal (Real.exp (1 / 2 - r)) := by
    have hsub : {x : ℝ | r < x} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp x)} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.le)
    have hfm : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) (gaussianReal 0 1) :=
      (Real.continuous_exp.measurable.ennreal_ofReal).aemeasurable
    have hmark := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal (Real.exp r))
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.exp (1 / 2)) := by
      have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
      have hmgf := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
        (by simp) 1
      simp only [mgf, id_eq, one_mul, zero_mul, NNReal.coe_one, one_pow, zero_add] at hmgf
      rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using hint)
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      rw [hmgf]
    rw [hlint] at hmark
    have hmul : ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | r < x} ≤
        ENNReal.ofReal (Real.exp (1 / 2)) :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) (zero_le : (0 : ℝ≥0∞) ≤ _)).trans hmark
    have hne : ENNReal.ofReal (Real.exp r) ≠ 0 := by simp [Real.exp_pos]
    have htop : ENNReal.ofReal (Real.exp r) ≠ ∞ := ENNReal.ofReal_ne_top
    have hdiv : ENNReal.ofReal (Real.exp (1 / 2)) / ENNReal.ofReal (Real.exp r) =
        ENNReal.ofReal (Real.exp (1 / 2 - r)) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos r), Real.exp_sub]
    calc gaussianReal 0 1 {x : ℝ | r < x}
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) / ENNReal.ofReal (Real.exp r) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop), mul_comm]; exact hmul
      _ = ENNReal.ofReal (Real.exp (1 / 2 - r)) := hdiv
  have hneg : gaussianReal 0 1 {x : ℝ | r < -x} ≤ ENNReal.ofReal (Real.exp (1 / 2 - r)) := by
    have hmp : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hset : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi r = {x : ℝ | r < -x} := rfl
    have heq : gaussianReal 0 1 {x : ℝ | r < -x} = gaussianReal 0 1 (Ioi r) := by
      rw [← hset, ← Measure.map_apply measurable_neg measurableSet_Ioi, hmp]
    rw [heq]; exact hpos
  have hunion : {x : ℝ | r < |x|} ⊆ {x : ℝ | r < x} ∪ {x : ℝ | r < -x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    rcases le_or_gt 0 x with h | h
    · left; simpa [abs_of_nonneg h] using hx
    · right; simpa [abs_of_neg h] using hx
  calc gaussianReal 0 1 {x : ℝ | r < |x|}
    _ ≤ gaussianReal 0 1 ({x : ℝ | r < x} ∪ {x : ℝ | r < -x}) := measure_mono hunion
    _ ≤ gaussianReal 0 1 {x : ℝ | r < x} + gaussianReal 0 1 {x : ℝ | r < -x} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2 - r)) + ENNReal.ofReal (Real.exp (1 / 2 - r)) :=
      add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (1 / 2 - r)) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private lemma P0_Ωgood_compl : P0 Ωgoodᶜ = 0 := by
  have hcompl : Ωgoodᶜ = ⋃ m : ℕ,
      limsup (fun n : ℕ => ⋃ k ∈ Finset.range (2 ^ n),
        {ω : Ω0 | (n : ℝ) + m + 1 < |ω (m, some (n, k))|}) atTop := by
    ext ω
    simp only [Ωgood, mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, not_le,
      mem_iUnion, Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, Finset.mem_range]
  rw [hcompl]
  refine measure_iUnion_null fun m => ?_
  apply measure_limsup_atTop_eq_zero
  have hbound : ∀ n : ℕ,
      P0 (⋃ k ∈ Finset.range (2 ^ n), {ω : Ω0 | (n : ℝ) + m + 1 < |ω (m, some (n, k))|}) ≤
        ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) := by
    intro n
    calc P0 (⋃ k ∈ Finset.range (2 ^ n), {ω : Ω0 | (n : ℝ) + m + 1 < |ω (m, some (n, k))|})
      _ ≤ ∑ k ∈ Finset.range (2 ^ n), P0 {ω : Ω0 | (n : ℝ) + m + 1 < |ω (m, some (n, k))|} :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (2 ^ n), ENNReal.ofReal (2 * Real.exp (1 / 2 - ((n : ℝ) + m + 1))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmap : P0 {ω : Ω0 | (n : ℝ) + m + 1 < |ω (m, some (n, k))|} =
            gaussianReal 0 1 {x : ℝ | (n : ℝ) + m + 1 < |x|} := by
          have hmset : MeasurableSet {x : ℝ | (n : ℝ) + m + 1 < |x|} :=
            measurableSet_lt measurable_const measurable_id.abs
          have hmp := measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) (m, some (n, k))
          exact hmp.measure_preimage hmset.nullMeasurableSet
        rw [hmap]
        exact gaussianReal_tail_le _
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.exp (1 / 2 - ((n : ℝ) + m + 1)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast; rfl
      _ ≤ ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hexp : Real.exp (1 / 2 - ((n : ℝ) + m + 1)) ≤ Real.exp (1 / 2) * (Real.exp 1)⁻¹ ^ n := by
          rw [show (1 / 2 : ℝ) - ((n : ℝ) + m + 1) = (1 / 2 - (n : ℝ)) - (m + 1) by ring]
          have hle1 : Real.exp ((1 / 2 - (n : ℝ)) - (m + 1)) ≤ Real.exp (1 / 2 - (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          have heq2 : Real.exp (1 / 2 - (n : ℝ)) = Real.exp (1 / 2) * (Real.exp 1)⁻¹ ^ n := by
            have hn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
              rw [← Real.exp_nat_mul, mul_one]
            rw [Real.exp_sub, div_eq_mul_inv, hn, inv_pow]
          linarith
        calc (2 : ℝ) ^ n * (2 * Real.exp (1 / 2 - ((n : ℝ) + m + 1)))
          _ ≤ (2 : ℝ) ^ n * (2 * (Real.exp (1 / 2) * (Real.exp 1)⁻¹ ^ n)) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
          _ = 2 * Real.exp (1 / 2) * ((2 : ℝ) ^ n * (Real.exp 1)⁻¹ ^ n) := by ring
          _ = 2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n := by
            rw [← mul_pow, ← div_eq_mul_inv]
  have hlt : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]
    exact Real.exp_one_gt_two
  have hsum : Summable (fun n : ℕ => 2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  have htsum_ne : (∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htsum_ne (ENNReal.tsum_le_tsum hbound)

private noncomputable def blockLevel (m n : ℕ) (u : ℝ) (ω : Ω0) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), ω (m, some (n, k)) * tent n k u

private lemma continuous_blockLevel (m n : ℕ) (ω : Ω0) : Continuous (fun u => blockLevel m n u ω) := by
  unfold blockLevel
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_tent n k)

private lemma measurable_blockLevel (m n : ℕ) :
    Measurable (fun p : ℝ × Ω0 => blockLevel m n (clamp01 (p.1 - m)) p.2) := by
  unfold blockLevel
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.mul ?_ ?_
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact ((continuous_tent n k).comp (continuous_clamp01.comp (continuous_id.sub continuous_const))).measurable.comp measurable_fst

private lemma blockLevel_summable {ω : Ω0} (hω : ω ∈ Ωgood) (m : ℕ) :
    ∃ (g : ℕ → ℝ), Summable g ∧ ∀ n u, |blockLevel m n u ω| ≤ g n := by
  obtain ⟨N, hN⟩ := hω m
  set B : ℕ → ℝ := fun n =>
    if n < N then (∑ k ∈ Finset.range (2 ^ n), |ω (m, some (n, k))|) else (n : ℝ) + m + 1
  refine ⟨fun n => B n * ((1 / 2) * (1 / Real.sqrt 2) ^ n), ?_, ?_⟩
  · have htail : Summable (fun n : ℕ => ((n : ℝ) + m + 1) * ((1 / 2) * (1 / Real.sqrt 2) ^ n)) := by
      have hr : 0 ≤ 1 / Real.sqrt 2 := by positivity
      have hr1 : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
        exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (1 / Real.sqrt 2) ^ n) := by
        simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
          (r := 1 / Real.sqrt 2) (by rwa [Real.norm_of_nonneg hr])
      have h2 : Summable (fun n : ℕ => ((m : ℝ) + 1) * (1 / Real.sqrt 2) ^ n) :=
        (summable_geometric_of_lt_one hr hr1).mul_left _
      have h3 := (h1.add h2).mul_left (1 / 2 : ℝ)
      refine h3.congr fun n => by ring
    refine (summable_congr_cofinite ?_).mp htail
    rw [Filter.EventuallyEq, Nat.cofinite_eq_atTop]
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by simp [B, not_lt.mpr hn]⟩
  · intro n u
    have hBn : 0 ≤ B n := by
      dsimp [B]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · positivity
    refine abs_sum_tent_le n (fun k => ω (m, some (n, k))) (B n) hBn (fun k hk => ?_) u
    dsimp [B]
    split_ifs with hlt
    · exact Finset.single_le_sum (fun j _ => abs_nonneg (ω (m, some (n, j))))
        (Finset.mem_range.mpr hk)
    · exact hN n (not_lt.mp hlt) k hk

private noncomputable def blockSum (m : ℕ) (u : ℝ) (ω : Ω0) : ℝ :=
  ω (m, none) * u + ∑' n : ℕ, blockLevel m n u ω

private lemma blockSum_zero {ω : Ω0} (_hω : ω ∈ Ωgood) (m : ℕ) : blockSum m 0 ω = 0 := by
  unfold blockSum blockLevel
  have h0 : ∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n), ω (m, some (n, k)) * tent n k 0 = 0 := by
    intro n
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tent_eq_zero_of_le n k (by positivity), mul_zero]
  simp [h0]

private lemma continuous_blockSum {ω : Ω0} (hω : ω ∈ Ωgood) (m : ℕ) :
    Continuous (fun u => blockSum m u ω) := by
  unfold blockSum
  refine (continuous_const.mul continuous_id).add ?_
  obtain ⟨g, hg_sum, hg_le⟩ := blockLevel_summable hω m
  exact continuous_tsum (fun n => continuous_blockLevel m n ω) hg_sum
    (fun n u => by simpa [Real.norm_eq_abs] using hg_le n u)

private noncomputable def W_fin (M N : ℕ) (t : ℝ≥0) (ω : Ω0) : ℝ :=
  ∑ m ∈ Finset.range M,
    (ω (m, none) * clamp01 ((t : ℝ) - m) +
      ∑ n ∈ Finset.range N, blockLevel m n (clamp01 ((t : ℝ) - m)) ω)

private noncomputable def W0 (t : ℝ≥0) (ω : Ω0) : ℝ :=
  if ω ∈ Ωgood then
    ∑ m ∈ Finset.range (Nat.floor (t : ℝ) + 1), blockSum m (clamp01 ((t : ℝ) - m)) ω
  else 0

private lemma W0_eq_sum_range {ω : Ω0} (hω : ω ∈ Ωgood) {M : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ M) :
    W0 t ω = ∑ m ∈ Finset.range M, blockSum m (clamp01 ((t : ℝ) - m)) ω := by
  unfold W0
  rw [if_pos hω]
  set K1 := Nat.floor (t : ℝ) + 1
  have hzero : ∀ m : ℕ, K1 ≤ m → blockSum m (clamp01 ((t : ℝ) - m)) ω = 0 := by
    intro m hm
    have hlt : (t : ℝ) < m := by
      have h1 : (t : ℝ) < (K1 : ℝ) := by push_cast [K1]; exact Nat.lt_floor_add_one (t : ℝ)
      exact lt_of_lt_of_le h1 (by exact_mod_cast hm)
    rw [clamp01_eq_zero (by linarith), blockSum_zero hω]
  by_cases hKM : K1 ≤ M
  · refine Finset.sum_subset (Finset.range_mono hKM) (fun m _ hm => ?_)
    exact hzero m (not_lt.mp (by simpa [Finset.mem_range] using hm))
  · push Not at hKM
    have hM_ge : ∀ m, M ≤ m → blockSum m (clamp01 ((t : ℝ) - m)) ω = 0 := by
      intro m hm
      have hle : (t : ℝ) ≤ m := ht.trans (by exact_mod_cast hm)
      rw [clamp01_eq_zero (by linarith), blockSum_zero hω]
    symm
    refine Finset.sum_subset (Finset.range_mono hKM.le) (fun m _ hm => ?_)
    exact hM_ge m (not_lt.mp (by simpa [Finset.mem_range] using hm))

private lemma W0_continuous (ω : Ω0) : Continuous (fun t : ℝ≥0 => W0 t ω) := by
  by_cases hω : ω ∈ Ωgood
  · rw [continuous_iff_continuousAt]
    intro t0
    set M : ℕ := Nat.floor (t0 : ℝ) + 2
    have hlt : (t0 : ℝ) < M := by
      have := Nat.lt_floor_add_one (t0 : ℝ)
      push_cast [M]; linarith
    have hev : (fun t : ℝ≥0 => W0 t ω) =ᶠ[𝓝 t0]
        (fun t : ℝ≥0 => ∑ m ∈ Finset.range M, blockSum m (clamp01 ((t : ℝ) - m)) ω) := by
      have hopen : IsOpen {t : ℝ≥0 | (t : ℝ) < M} :=
        isOpen_lt NNReal.continuous_coe continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact W0_eq_sum_range hω ht.le
    refine (ContinuousAt.congr ?_ hev.symm)
    have hcont : Continuous (fun t : ℝ≥0 => ∑ m ∈ Finset.range M, blockSum m (clamp01 ((t : ℝ) - m)) ω) :=
      continuous_finsetSum _ fun m _ =>
        (continuous_blockSum hω m).comp (continuous_clamp01.comp (NNReal.continuous_coe.sub continuous_const))
    exact hcont.continuousAt
  · have : (fun t : ℝ≥0 => W0 t ω) = fun _ => 0 := by ext t; simp [W0, hω]
    rw [this]; exact continuous_const

private lemma tendsto_W_fin_W0 {ω : Ω0} (hω : ω ∈ Ωgood) {M : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ M) :
    Tendsto (fun N => W_fin M N t ω) atTop (𝓝 (W0 t ω)) := by
  rw [W0_eq_sum_range hω ht]
  unfold W_fin blockSum
  refine tendsto_finsetSum _ fun m _ => ?_
  refine tendsto_const_nhds.add ?_
  obtain ⟨g, hg_sum, hg_le⟩ := blockLevel_summable hω m
  have hsum : Summable (fun n => blockLevel m n (clamp01 ((t : ℝ) - m)) ω) :=
    Summable.of_norm_bounded hg_sum (fun n => by simpa [Real.norm_eq_abs] using hg_le n _)
  exact hsum.hasSum.tendsto_sum_nat

private lemma measurable_W0_joint : Measurable (fun p : ℝ × Ω0 => W0 p.1.toNNReal p.2) := by
  set F : ℕ → ℝ × Ω0 → ℝ := fun N p =>
    if p.2 ∈ Ωgood then W_fin (Nat.floor (p.1.toNNReal : ℝ) + 1) N p.1.toNNReal p.2 else 0
  have hWfin_m : ∀ (M N : ℕ), Measurable (fun p : ℝ × Ω0 => W_fin M N p.1.toNNReal p.2) := by
    intro M N
    unfold W_fin
    refine Finset.measurable_sum _ fun m _ => ?_
    refine Measurable.add ?_ (Finset.measurable_sum _ fun n _ => ?_)
    · exact ((measurable_pi_apply _).comp measurable_snd).mul
        ((continuous_clamp01.comp (continuous_id.sub continuous_const)).measurable.comp
          (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_fst)))
    · exact (measurable_blockLevel m n).comp
        ((measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_fst)).prodMk
          measurable_snd)
  have hfloor_m : Measurable (fun p : ℝ × Ω0 => Nat.floor (p.1.toNNReal : ℝ)) :=
    Nat.measurable_floor.comp
      (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_fst))
  have hFm : ∀ N : ℕ, Measurable (F N) := by
    intro N s hs
    have heq : F N ⁻¹' s =
        ⋃ k : ℕ, ({p : ℝ × Ω0 | Nat.floor (p.1.toNNReal : ℝ) = k} ∩
          (fun p : ℝ × Ω0 => if p.2 ∈ Ωgood then W_fin (k + 1) N p.1.toNNReal p.2 else 0) ⁻¹' s) := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hp; exact ⟨Nat.floor (p.1.toNNReal : ℝ), rfl, hp⟩
      · rintro ⟨k, hk, hp⟩; dsimp only [F]; rw [hk]; exact hp
    rw [heq]
    refine MeasurableSet.iUnion fun k => ?_
    refine MeasurableSet.inter (hfloor_m (measurableSet_singleton k)) ?_
    exact (Measurable.ite (measurableSet_Ωgood.preimage measurable_snd)
      (hWfin_m (k + 1) N) measurable_const) hs
  refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hω : p.2 ∈ Ωgood
  · have hle : (p.1.toNNReal : ℝ) ≤ (Nat.floor (p.1.toNNReal : ℝ) + 1 : ℕ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have ht := tendsto_W_fin_W0 hω hle
    simpa [F, hω] using ht
  · simp [F, W0, hω]

private def negΩ (ω : Ω0) : Ω0 := fun i => -ω i

private lemma measurable_negΩ : Measurable negΩ :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).neg

private lemma negΩ_mem_Ωgood {ω : Ω0} : negΩ ω ∈ Ωgood ↔ ω ∈ Ωgood := by
  simp [Ωgood, negΩ]

private lemma W0_negΩ (t : ℝ≥0) (ω : Ω0) : W0 t (negΩ ω) = - W0 t ω := by
  by_cases hω : ω ∈ Ωgood
  · unfold W0
    rw [if_pos (negΩ_mem_Ωgood.mpr hω), if_pos hω, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold blockSum blockLevel
    simp only [negΩ, neg_mul, Finset.sum_neg_distrib, tsum_neg]
    ring
  · unfold W0
    rw [if_neg (mt negΩ_mem_Ωgood.mp hω), if_neg hω, neg_zero]

private lemma P0_map_negΩ : P0.map negΩ = P0 := by
  unfold P0 negΩ
  rw [Measure.infinitePi_map_pi (μ := fun _ : Idx => gaussianReal 0 1) (fun _ => measurable_neg)]
  congr 1; funext i
  simpa using gaussianReal_map_neg (μ := 0) (v := 1)

private lemma charFun_W_fin (M N : ℕ) (I : Finset ℝ≥0) (L : StrongDual ℝ (I → ℝ)) :
    ∫ ω : Ω0, Complex.exp ((L (I.restrict (W_fin M N · ω)) : ℂ) * Complex.I) ∂P0 =
      Complex.exp (-((∑ s : I, ∑ t : I, L (Pi.single s 1) * L (Pi.single t 1) *
        ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) : ℝ) : ℂ) / 2) := by
  set c : I → ℝ := fun t => L (Pi.single t 1)
  have hL : ∀ x : I → ℝ, L x = ∑ t : I, c t * x t := by
    intro x
    conv_lhs => rw [show x = ∑ t : I, x t • Pi.single t (1 : ℝ) by
      ext s; simp [Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]
  set S0 : Finset Idx := (Finset.range M).image (fun m => (m, none))
  set S1 : Finset Idx := (Finset.range M).biUnion fun m =>
    (Finset.range N).biUnion fun n =>
      (Finset.range (2 ^ n)).image fun k => (m, some (n, k))
  set S : Finset Idx := S0 ∪ S1
  set coeff : Idx → ℝ := fun idx =>
    match idx with
    | (m, none) => ∑ t : I, c t * clamp01 ((t.1 : ℝ) - m)
    | (m, some (n, k)) => ∑ t : I, c t * tent n k (clamp01 ((t.1 : ℝ) - m))
  have hLin : ∀ ω : Ω0, L (I.restrict (W_fin M N · ω)) = ∑ idx ∈ S, coeff idx * ω idx := by
    intro ω
    rw [hL]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [S0, S1, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range] at hx0 hx1
      rcases hx0 with ⟨m, _, rfl⟩
      rcases hx1 with ⟨_, _, _, _, _, _, h⟩
      simp at h
    rw [Finset.sum_union hdisj]
    have hS0 : ∑ idx ∈ S0, coeff idx * ω idx =
        ∑ m ∈ Finset.range M, (∑ t : I, c t * clamp01 ((t.1 : ℝ) - m)) * ω (m, none) := by
      rw [Finset.sum_image]
      intro a _ b _ h; exact Prod.mk.inj h |>.1
    have hS1 : ∑ idx ∈ S1, coeff idx * ω idx =
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
          (∑ t : I, c t * tent n k (clamp01 ((t.1 : ℝ) - m))) * ω (m, some (n, k)) := by
      unfold S1
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ h; exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).2
        · intro n1 _ n2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).1.symm
      · intro m1 _ m2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hS0, hS1]
    have hrest : ∀ t : I, I.restrict (W_fin M N · ω) t = W_fin M N t.1 ω := fun _ => rfl
    simp_rw [hrest]
    unfold W_fin blockLevel
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range M)]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => by
        refine Finset.sum_congr rfl fun t _ => by ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (2 ^ n))]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun t _ => by ring
  have hint_prod :
      ∫ ω : Ω0, Complex.exp (((∑ idx ∈ S, coeff idx * ω idx : ℝ) : ℂ) * Complex.I) ∂P0 =
        Complex.exp (-((∑ idx ∈ S, coeff idx ^ 2 : ℝ) : ℂ) / 2) := by
    have hrew : (fun ω : Ω0 => Complex.exp (((∑ idx ∈ S, coeff idx * ω idx : ℝ) : ℂ) * Complex.I)) =
        fun ω => (fun y : S → ℝ => ∏ i : S, Complex.exp (((coeff i.1 * y i : ℝ) : ℂ) * Complex.I)) (S.restrict ω) := by
      ext ω
      dsimp only
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.sum_coe_sort S]
      congr 1; congr 1
      push_cast; rfl
    rw [hrew, P0]
    have hmeas_f : AEStronglyMeasurable
        (fun y : S → ℝ => ∏ i : S, Complex.exp (((coeff i.1 * y i : ℝ) : ℂ) * Complex.I))
        (Measure.pi fun _ : S => gaussianReal 0 1) := by
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_finsetProd _ fun i _ =>
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_apply i))).mul continuous_const)
    rw [integral_restrict_infinitePi (μ := fun _ : Idx => gaussianReal 0 1) hmeas_f]
    rw [integral_fintype_prod_eq_prod (f := fun (i : S) (x : ℝ) => Complex.exp (((coeff i.1 * x : ℝ) : ℂ) * Complex.I))]
    have hfac : ∀ i : S,
        ∫ x : ℝ, Complex.exp (((coeff i.1 * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
          Complex.exp (-((coeff i.1 ^ 2 : ℝ) : ℂ) / 2) := by
      intro i
      have hcf := charFun_gaussianReal (μ := 0) (v := 1) (coeff i.1)
      rw [charFun_apply_real] at hcf
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, zero_sub] at hcf
      convert hcf using 1
      · congr 1; ext x; congr 1; push_cast; ring
      · push_cast; ring
    simp_rw [hfac]
    rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
    congr 1; congr 1; congr 1
    rw [← Complex.ofReal_sum]
    congr 1
    exact Finset.sum_coe_sort S (fun idx => coeff idx ^ 2)
  have hvar : ∑ idx ∈ S, coeff idx ^ 2 =
      ∑ s : I, ∑ t : I, c s * c t *
        ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [S0, S1, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range] at hx0 hx1
      rcases hx0 with ⟨m, _, rfl⟩; rcases hx1 with ⟨_, _, _, _, _, _, h⟩; simp at h
    rw [Finset.sum_union hdisj]
    have hS0 : ∑ idx ∈ S0, coeff idx ^ 2 =
        ∑ m ∈ Finset.range M, (∑ t : I, c t * clamp01 ((t.1 : ℝ) - m)) ^ 2 := by
      rw [Finset.sum_image]; intro a _ b _ h; exact (Prod.mk.inj h).1
    have hS1 : ∑ idx ∈ S1, coeff idx ^ 2 =
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
          (∑ t : I, c t * tent n k (clamp01 ((t.1 : ℝ) - m))) ^ 2 := by
      unfold S1
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ h; exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).2
        · intro n1 _ n2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).2)).1.symm
      · intro m1 _ m2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hS0, hS1, ← Finset.sum_add_distrib]
    have hexpand : ∀ m ∈ Finset.range M,
        (∑ t : I, c t * clamp01 ((t.1 : ℝ) - m)) ^ 2 +
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
            (∑ t : I, c t * tent n k (clamp01 ((t.1 : ℝ) - m))) ^ 2 =
        ∑ s : I, ∑ t : I, c s * c t *
          S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) := by
      intro m _
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      have h1 : ∀ s t : I,
          S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) =
            clamp01 ((s.1 : ℝ) - m) * clamp01 ((t.1 : ℝ) - m) +
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              tent n k (clamp01 ((s.1 : ℝ) - m)) * tent n k (clamp01 ((t.1 : ℝ) - m)) := fun s t =>
        S_dyadic_eq_sum N (clamp01_nonneg _) (clamp01_le_one _) (clamp01_nonneg _) (clamp01_le_one _)
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      · have hcomm1 :
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
              ∑ s : I, ∑ t : I,
                c s * tent n k (clamp01 ((s.1 : ℝ) - m)) *
                  (c t * tent n k (clamp01 ((t.1 : ℝ) - m))) =
            ∑ s : I, ∑ t : I,
              ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
                c s * c t * (tent n k (clamp01 ((s.1 : ℝ) - m)) *
                  tent n k (clamp01 ((t.1 : ℝ) - m))) := by
          trans (∑ n ∈ Finset.range N, ∑ s : I, ∑ t : I, ∑ k ∈ Finset.range (2 ^ n),
              c s * c t * (tent n k (clamp01 ((s.1 : ℝ) - m)) *
                tent n k (clamp01 ((t.1 : ℝ) - m))))
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_comm (s := Finset.range (2 ^ n)) (t := Finset.univ)]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm (s := Finset.range (2 ^ n)) (t := Finset.univ)]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
        rw [hcomm1]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hexpand]
    rw [Finset.sum_comm (s := Finset.range M) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm (s := Finset.range M) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
  simp_rw [hLin]
  rw [hint_prod, hvar]

private lemma measurable_W0_eval (t : ℝ≥0) : Measurable (W0 t) := by
  have heq : W0 t = fun ω => W0 ((t : ℝ).toNNReal) ω := by ext ω; simp
  rw [heq]
  exact measurable_W0_joint.comp (measurable_const.prodMk measurable_id)

private lemma W0_isBrownianReal : IsBrownianReal W0 P0 where
  hasLaw I := by
    have hmI : Measurable (fun ω : Ω0 => I.restrict (W0 · ω)) :=
      measurable_pi_lambda _ fun t => measurable_W0_eval t.1
    refine ⟨hmI.aemeasurable, ?_⟩
    apply Measure.ext_of_charFunDual
    ext L
    set c : I → ℝ := fun t => L (Pi.single t 1)
    have hL : ∀ x : I → ℝ, L x = ∑ t : I, c t * x t := by
      intro x
      conv_lhs => rw [show x = ∑ t : I, x t • Pi.single t (1 : ℝ) by
        ext s; simp [Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]
    set M : ℕ := ∑ t ∈ I, (Nat.floor (t : ℝ) + 1)
    have htM : ∀ t : I, (t.1 : ℝ) ≤ M := by
      intro t
      have hle : Nat.floor (t.1 : ℝ) + 1 ≤ M :=
        Finset.single_le_sum (f := fun u : ℝ≥0 => Nat.floor (u : ℝ) + 1)
          (fun _ _ => Nat.zero_le _) t.2
      exact (Nat.lt_floor_add_one (t.1 : ℝ)).le.trans (by exact_mod_cast hle)
    have hLHS_tend :
        Tendsto (fun N => ∫ ω : Ω0, Complex.exp ((L (I.restrict (W_fin M N · ω)) : ℂ) * Complex.I) ∂P0)
          atTop (𝓝 (charFunDual (P0.map (fun ω => I.restrict (W0 · ω))) L)) := by
      rw [charFunDual_apply, integral_map hmI.aemeasurable (by fun_prop)]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
      · intro N
        have hm : Measurable (fun ω : Ω0 => I.restrict (W_fin M N · ω)) := by
          refine measurable_pi_lambda _ fun t => ?_
          unfold W_fin blockLevel
          refine Finset.measurable_sum _ fun m _ => Measurable.add ?_ (Finset.measurable_sum _ fun n _ => ?_)
          · exact (measurable_pi_apply _).mul measurable_const
          · exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).mul measurable_const
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).measurable.comp hm
            |>.aestronglyMeasurable
      · intro N
        refine ae_of_all _ fun ω => ?_
        rw [Complex.norm_exp_ofReal_mul_I]
      · have hae : ∀ᵐ ω ∂P0, ω ∈ Ωgood := by
          rw [ae_iff]; exact P0_Ωgood_compl
        filter_upwards [hae] with ω hω
        have hpi : Tendsto (fun N => I.restrict (W_fin M N · ω)) atTop (𝓝 (I.restrict (W0 · ω))) :=
          tendsto_pi_nhds.mpr fun t => tendsto_W_fin_W0 hω (htM t)
        exact (Complex.continuous_exp.continuousAt.tendsto.comp
          (((Complex.continuous_ofReal.continuousAt.tendsto.comp
            (L.continuous.continuousAt.tendsto.comp hpi)).mul tendsto_const_nhds)))
    have hRHS_tend :
        Tendsto (fun N => Complex.exp (-((∑ s : I, ∑ t : I, c s * c t *
          ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) : ℝ) : ℂ) / 2))
          atTop (𝓝 (Complex.exp (-((∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ) / 2))) := by
      have hS_tend : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          Tendsto (fun N => S_dyadic N u v) atTop (𝓝 (min u v)) := by
        intro u v hu0 hu1 hv0 hv1
        have hzero : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hdiff : Tendsto (fun N => S_dyadic N u v - min u v) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (Filter.Eventually.of_forall fun N => ?_) hzero
          have hb := S_dyadic_sub_min_bounds N hu0 hu1 hv0 hv1
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1, one_div_pow]
          exact hb.2
        simpa using hdiff.add_const (min u v)
      have hreal : Tendsto (fun N => ∑ s : I, ∑ t : I, c s * c t *
          ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)))
          atTop (𝓝 (∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ))) := by
        refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => ?_
        rw [← sum_min_clamp01_eq (NNReal.coe_nonneg s.1) (htM s) (NNReal.coe_nonneg t.1) (htM t)]
        exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun m _ =>
          hS_tend _ _ (clamp01_nonneg _) (clamp01_le_one _) (clamp01_nonneg _) (clamp01_le_one _))
      have hcplx : Tendsto (fun N => ((∑ s : I, ∑ t : I, c s * c t *
          ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) : ℝ) : ℂ))
          atTop (𝓝 ((∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      exact Complex.continuous_exp.continuousAt.tendsto.comp (hcplx.neg.div_const 2)
    have hLHS_eq : charFunDual (P0.map (fun ω => I.restrict (W0 · ω))) L =
        Complex.exp (-((∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ) / 2) := by
      have hseq : (fun N => ∫ ω : Ω0, Complex.exp ((L (I.restrict (W_fin M N · ω)) : ℂ) * Complex.I) ∂P0) =
          (fun N => Complex.exp (-((∑ s : I, ∑ t : I, c s * c t *
            ∑ m ∈ Finset.range M, S_dyadic N (clamp01 ((s.1 : ℝ) - m)) (clamp01 ((t.1 : ℝ) - m)) : ℝ) : ℂ) / 2)) := by
        ext N; exact charFun_W_fin M N I L
      rw [hseq] at hLHS_tend
      exact tendsto_nhds_unique hLHS_tend hRHS_tend
    have hproj_eq : charFunDual (BrownianReal.projectiveFamily I) L =
        Complex.exp (-((∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ) / 2) := by
      rw [IsGaussian.charFunDual_eq', BrownianReal.integral_id_projectiveFamily', map_zero,
        Complex.ofReal_zero, zero_mul, zero_sub,
        covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
        ← covariance_self L.measurable.aemeasurable]
      have hcov : cov[L, L; BrownianReal.projectiveFamily I] =
          ∑ s : I, ∑ t : I, c s * c t * min (s.1 : ℝ) (t.1 : ℝ) := by
        have hfun : (L : (I → ℝ) → ℝ) = fun x => ∑ t : I, c t * x t := funext hL
        rw [hfun, covariance_fun_sum_fun_sum]
        · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [covariance_const_mul_left, covariance_const_mul_right,
            BrownianReal.covariance_eval_projectiveFamily, NNReal.coe_min]
          ring
        · exact fun s => ((IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I)).eval s).memLp_two.const_mul _
        · exact fun t => ((IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I)).eval t).memLp_two.const_mul _
      rw [hcov]
      congr 1
      rw [neg_div]
    rw [hLHS_eq, hproj_eq]
  cont := Filter.Eventually.of_forall W0_continuous

/-! ### Part 4: Brownian bridge 2-point Gaussian limits -/

private noncomputable def Z0 (ω : Ω0) : ℝ := W0 1 ω

private noncomputable def Q0 (s : ℝ) (ω : Ω0) : ℝ :=
  (W0 s.toNNReal ω - s * W0 1 ω) / s

private lemma measurable_Z0 : Measurable Z0 := measurable_W0_eval 1

private lemma measurable_Q0 (s : ℝ) : Measurable (Q0 s) :=
  ((measurable_W0_eval s.toNNReal).sub (measurable_const.mul (measurable_W0_eval 1))).div_const s

private lemma Z0_negΩ (ω : Ω0) : Z0 (negΩ ω) = -Z0 ω := W0_negΩ 1 ω

private lemma Q0_negΩ (s : ℝ) (ω : Ω0) : Q0 s (negΩ ω) = -Q0 s ω := by
  unfold Q0
  rw [W0_negΩ, W0_negΩ]
  ring

private lemma hasLaw_Z0 : HasLaw Z0 (gaussianReal 0 1) P0 :=
  W0_isBrownianReal.hasLaw_eval 1

private lemma covariance_Z0_Q0 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    cov[Z0, Q0 s; P0] = 0 := by
  have hW := W0_isBrownianReal
  have hm1 : MemLp (W0 1) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  have hms : MemLp (W0 s.toNNReal) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two
  have hrew : Q0 s = fun ω => s⁻¹ * (W0 s.toNNReal ω - s * W0 1 ω) := by
    ext ω; unfold Q0; ring
  have hZ : Z0 = W0 1 := rfl
  rw [hrew, hZ, covariance_const_mul_right, covariance_fun_sub_right hm1 hms (hm1.const_mul s),
    covariance_const_mul_right, hW.covariance_fun_eval, hW.covariance_fun_eval]
  have hmin1 : min (1 : ℝ≥0) s.toNNReal = s.toNNReal :=
    min_eq_right (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hs1.le))
  rw [hmin1, min_self, NNReal.coe_one, Real.coe_toNNReal s hs0.le]
  ring

private lemma covariance_Q0_Q0 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    cov[Q0 s, Q0 t; P0] = (min s t - s * t) / (s * t) := by
  have hW := W0_isBrownianReal
  have hm1 : MemLp (W0 1) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  have hms : MemLp (W0 s.toNNReal) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two
  have hmt : MemLp (W0 t.toNNReal) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two
  have hm_s1 : MemLp (fun ω => s * W0 1 ω) 2 P0 := hm1.const_mul s
  have hm_t1 : MemLp (fun ω => t * W0 1 ω) 2 P0 := hm1.const_mul t
  have hm_sub_t : MemLp (fun ω => W0 t.toNNReal ω - t * W0 1 ω) 2 P0 := hmt.sub hm_t1
  have hrew : ∀ u : ℝ, Q0 u = fun ω => u⁻¹ * (W0 u.toNNReal ω - u * W0 1 ω) := fun u => by
    ext ω; unfold Q0; ring
  rw [hrew s, hrew t, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_left hms hm_s1 hm_sub_t,
    covariance_fun_sub_right hms hmt hm_t1,
    covariance_fun_sub_right hm_s1 hmt hm_t1,
    covariance_const_mul_left, covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_right,
    hW.covariance_fun_eval, hW.covariance_fun_eval, hW.covariance_fun_eval, hW.covariance_fun_eval]
  have hmin_st : min (s.toNNReal : ℝ) (t.toNNReal : ℝ) = min s t := by
    rw [Real.coe_toNNReal s hs0.le, Real.coe_toNNReal t ht0.le]
  have hmin_s1 : min (s.toNNReal : ℝ) ((1 : ℝ≥0) : ℝ) = s := by
    rw [Real.coe_toNNReal s hs0.le, NNReal.coe_one, min_eq_left hs1.le]
  have hmin_1t : min ((1 : ℝ≥0) : ℝ) (t.toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal t ht0.le, NNReal.coe_one, min_eq_right ht1.le]
  simp_rw [NNReal.coe_min]
  rw [hmin_st, hmin_s1, hmin_1t, min_self, NNReal.coe_one]
  field_simp [hs0.ne', ht0.ne']
  ring

private lemma integral_Q0 {s : ℝ} : ∫ ω, Q0 s ω ∂P0 = 0 := by
  have hW := W0_isBrownianReal
  have hrew : Q0 s = fun ω => s⁻¹ * (W0 s.toNNReal ω - s * W0 1 ω) := by
    ext ω; unfold Q0; ring
  rw [hrew, integral_const_mul, integral_sub (hW.integrable_eval _) ((hW.integrable_eval _).const_mul _),
    integral_const_mul, hW.integral_eval, hW.integral_eval]
  ring

private lemma hasGaussianLaw_triple (s t : ℝ) :
    HasGaussianLaw (fun ω : Ω0 =>
      (fun _ : Fin 1 => Z0 ω, fun i : Fin 2 => if i = 0 then Q0 s ω else Q0 t ω)) P0 := by
  set I : Finset ℝ≥0 := {1, s.toNNReal, t.toNNReal}
  have hG : HasGaussianLaw (fun ω => I.restrict (W0 · ω)) P0 :=
    W0_isBrownianReal.isGaussianProcess.hasGaussianLaw I
  set e1 : I := ⟨1, by simp [I]⟩
  set es : I := ⟨s.toNNReal, by simp [I]⟩
  set et : I := ⟨t.toNNReal, by simp [I]⟩
  let T : (I → ℝ) →L[ℝ] (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    { toFun := fun x =>
        (fun _ => x e1, fun i => if i = 0 then (x es - s * x e1) / s else (x et - t * x e1) / t)
      map_add' := fun x y => by
        ext i <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        split_ifs <;> ring
      cont := by
        have hce1 : Continuous (fun x : I → ℝ => x e1) := continuous_apply e1
        have hces : Continuous (fun x : I → ℝ => x es) := continuous_apply es
        have hcet : Continuous (fun x : I → ℝ => x et) := continuous_apply et
        refine Continuous.prodMk (continuous_pi fun _ => hce1)
          (continuous_pi fun i => ?_)
        split_ifs
        · exact (hces.sub (continuous_const.mul hce1)).div_const s
        · exact (hcet.sub (continuous_const.mul hce1)).div_const t }
  exact hG.map_of_measurable T T.continuous.measurable

private lemma hasGaussianLaw_Q0 (s : ℝ) : HasGaussianLaw (Q0 s) P0 := by
  have h := (hasGaussianLaw_triple s s).snd.eval 0
  simpa using h

private lemma hasGaussianLaw_Q0_sub (s t : ℝ) :
    HasGaussianLaw (fun ω => Q0 s ω - Q0 t ω) P0 := by
  have h := (hasGaussianLaw_triple s t).snd
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    { toFun := fun g => g 0 - g 1
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      cont := (continuous_apply (0 : Fin 2) : Continuous fun g : Fin 2 → ℝ => g 0).sub
        (continuous_apply (1 : Fin 2)) }
  have hmap := h.map_of_measurable L L.continuous.measurable
  have hfun : (L ∘ fun ω (i : Fin 2) => if i = 0 then Q0 s ω else Q0 t ω) =
      fun ω => Q0 s ω - Q0 t ω := by
    ext ω; simp [L]
  rwa [hfun] at hmap

private lemma indepFun_Z0_min_Q0 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    IndepFun Z0 (fun ω => min (Q0 s ω) (Q0 t ω)) P0 := by
  have hG := hasGaussianLaw_triple s t
  have hind : IndepFun (fun ω (_ : Fin 1) => Z0 ω)
      (fun ω (i : Fin 2) => if i = 0 then Q0 s ω else Q0 t ω) P0 := by
    refine hG.indepFun_of_covariance_eval fun _ j => ?_
    fin_cases j
    · simpa using covariance_Z0_Q0 hs0 hs1
    · simpa using covariance_Z0_Q0 ht0 ht1
  have hm1 : Measurable (fun f : Fin 1 → ℝ => f 0) := measurable_pi_apply (0 : Fin 1)
  have hm2 : Measurable (fun g : Fin 2 → ℝ => min (g 0) (g 1)) :=
    (measurable_pi_apply (0 : Fin 2)).min (measurable_pi_apply (1 : Fin 2))
  have hcomp := hind.comp hm1 hm2
  simpa [Function.comp_def] using hcomp

private lemma hasLaw_Q0 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasLaw (Q0 s) (gaussianReal 0 ⟨(1 - s) / s, div_nonneg (by linarith) hs0.le⟩) P0 := by
  have hG := hasGaussianLaw_Q0 s
  refine ⟨(measurable_Q0 s).aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, integral_Q0]
  have hvar : Var[Q0 s; P0] = (1 - s) / s := by
    rw [← covariance_self (measurable_Q0 s).aemeasurable,
      covariance_Q0_Q0 hs0 hs1 hs0 hs1, min_self]
    field_simp [hs0.ne']
  rw [hvar]
  congr 1
  ext
  exact Real.coe_toNNReal _ (div_nonneg (by linarith) hs0.le)

private lemma hasLaw_Q0_sub {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasLaw (fun ω => Q0 s ω - Q0 t ω)
      (gaussianReal 0 ⟨|1 / s - 1 / t|, abs_nonneg _⟩) P0 := by
  have hG := hasGaussianLaw_Q0_sub s t
  have hms : MemLp (Q0 s) 2 P0 := (hasGaussianLaw_Q0 s).memLp_two
  have hmt : MemLp (Q0 t) 2 P0 := (hasGaussianLaw_Q0 t).memLp_two
  refine ⟨((measurable_Q0 s).sub (measurable_Q0 t)).aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal,
    integral_sub (hms.integrable one_le_two) (hmt.integrable one_le_two),
    integral_Q0, integral_Q0, sub_self]
  have hvar : Var[fun ω => Q0 s ω - Q0 t ω; P0] = |1 / s - 1 / t| := by
    rw [variance_fun_sub hms hmt,
      ← covariance_self (measurable_Q0 s).aemeasurable,
      ← covariance_self (measurable_Q0 t).aemeasurable,
      covariance_Q0_Q0 hs0 hs1 hs0 hs1,
      covariance_Q0_Q0 ht0 ht1 ht0 ht1,
      covariance_Q0_Q0 hs0 hs1 ht0 ht1, min_self, min_self]
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hs0 hst))]
      field_simp [hs0.ne', ht0.ne']; ring
    · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le ht0 hts))]
      field_simp [hs0.ne', ht0.ne']; ring
  rw [hvar]
  congr 1
  ext
  exact Real.coe_toNNReal _ (abs_nonneg _)

private lemma max_zero_min_symm (a b : ℝ) :
    max 0 (min a b) + max 0 (min (-a) (-b)) = (|a| + |b| - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_right (neg_le_neg hab), abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total 0 a with ha0 | ha0
    · have hb0 : 0 ≤ b := ha0.trans hab
      rw [max_eq_right ha0, max_eq_left (by linarith), abs_of_nonneg ha0, abs_of_nonneg hb0]; ring
    · rcases le_total 0 b with hb0 | hb0
      · rw [max_eq_left ha0, max_eq_left (by linarith), abs_of_nonpos ha0, abs_of_nonneg hb0]; ring
      · rw [max_eq_left ha0, max_eq_right (by linarith), abs_of_nonpos ha0, abs_of_nonpos hb0]; ring
  · rw [min_eq_right hba, min_eq_left (neg_le_neg hba), abs_of_nonneg (sub_nonneg.mpr hba)]
    rcases le_total 0 b with hb0 | hb0
    · have ha0 : 0 ≤ a := hb0.trans hba
      rw [max_eq_right hb0, max_eq_left (by linarith), abs_of_nonneg ha0, abs_of_nonneg hb0]; ring
    · rcases le_total 0 a with ha0 | ha0
      · rw [max_eq_left hb0, max_eq_left (by linarith), abs_of_nonneg ha0, abs_of_nonpos hb0]; ring
      · rw [max_eq_left hb0, max_eq_right (by linarith), abs_of_nonpos ha0, abs_of_nonpos hb0]; ring

private lemma integral_max_zero_min_Q0 {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ ω, max 0 (min (Q0 s ω) (Q0 t ω)) ∂P0 = K s t := by
  have hint_s : Integrable (fun ω => |Q0 s ω|) P0 :=
    ((hasGaussianLaw_Q0 s).integrable).norm
  have hint_t : Integrable (fun ω => |Q0 t ω|) P0 :=
    ((hasGaussianLaw_Q0 t).integrable).norm
  have hint_st : Integrable (fun ω => |Q0 s ω - Q0 t ω|) P0 :=
    ((hasGaussianLaw_Q0_sub s t).integrable).norm
  have hmeas_pos : Measurable (fun ω => max 0 (min (Q0 s ω) (Q0 t ω))) :=
    measurable_const.max ((measurable_Q0 s).min (measurable_Q0 t))
  have hmeas_neg : Measurable (fun ω => max 0 (min (-Q0 s ω) (-Q0 t ω))) :=
    measurable_const.max ((measurable_Q0 s).neg.min (measurable_Q0 t).neg)
  have hint_pos : Integrable (fun ω => max 0 (min (Q0 s ω) (Q0 t ω))) P0 := by
    refine hint_s.mono' hmeas_pos.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
  have hint_neg : Integrable (fun ω => max 0 (min (-Q0 s ω) (-Q0 t ω))) P0 := by
    refine hint_s.mono' hmeas_neg.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((min_le_left _ _).trans (neg_le_abs _))
  have hsym : ∫ ω, max 0 (min (-Q0 s ω) (-Q0 t ω)) ∂P0 =
      ∫ ω, max 0 (min (Q0 s ω) (Q0 t ω)) ∂P0 := by
    conv_rhs => rw [← P0_map_negΩ]
    rw [integral_map measurable_negΩ.aemeasurable hmeas_pos.aestronglyMeasurable]
    simp_rw [Q0_negΩ]
  have hsum : 2 * ∫ ω, max 0 (min (Q0 s ω) (Q0 t ω)) ∂P0 =
      ((∫ ω, |Q0 s ω| ∂P0) + (∫ ω, |Q0 t ω| ∂P0) - (∫ ω, |Q0 s ω - Q0 t ω| ∂P0)) / 2 := by
    have h1 : (∫ ω, max 0 (min (Q0 s ω) (Q0 t ω)) ∂P0) +
        (∫ ω, max 0 (min (-Q0 s ω) (-Q0 t ω)) ∂P0) =
        ∫ ω, (max 0 (min (Q0 s ω) (Q0 t ω)) + max 0 (min (-Q0 s ω) (-Q0 t ω))) ∂P0 :=
      (integral_add hint_pos hint_neg).symm
    rw [hsym, ← two_mul] at h1
    rw [h1]
    simp_rw [max_zero_min_symm]
    have hadd : Integrable (fun ω => |Q0 s ω| + |Q0 t ω|) P0 := hint_s.add hint_t
    rw [integral_div, integral_sub hadd hint_st, integral_add hint_s hint_t]
  have hIs : ∫ ω, |Q0 s ω| ∂P0 = Real.sqrt (2 * ((1 - s) / s) / Real.pi) := by
    have h := (hasLaw_Q0 hs0 hs1).integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
    exact h.trans (integral_abs_gaussianReal ⟨(1 - s) / s, div_nonneg (by linarith) hs0.le⟩)
  have hIt : ∫ ω, |Q0 t ω| ∂P0 = Real.sqrt (2 * ((1 - t) / t) / Real.pi) := by
    have h := (hasLaw_Q0 ht0 ht1).integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
    exact h.trans (integral_abs_gaussianReal ⟨(1 - t) / t, div_nonneg (by linarith) ht0.le⟩)
  have hIst : ∫ ω, |Q0 s ω - Q0 t ω| ∂P0 = Real.sqrt (2 * |1 / s - 1 / t| / Real.pi) := by
    have h := (hasLaw_Q0_sub hs0 hs1 ht0 ht1).integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
    exact h.trans (integral_abs_gaussianReal ⟨|1 / s - 1 / t|, abs_nonneg _⟩)
  have hfactor : ∀ r : ℝ, 0 ≤ r →
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * r / Real.pi) = Real.sqrt r / Real.pi := by
    intro r hr
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    have h2 : Real.sqrt (2 * r / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi * Real.sqrt r := by
      rw [show 2 * r / Real.pi = (2 / Real.pi) * r by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num)]
    rw [h1, h2]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    calc (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 / Real.sqrt Real.pi * Real.sqrt r)
      _ = Real.sqrt r / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by field_simp [hsq2, hsqp]
      _ = Real.sqrt r / Real.pi := by rw [hpisq]
  have hval : ∫ ω, max 0 (min (Q0 s ω) (Q0 t ω)) ∂P0 =
      (Real.sqrt (2 * ((1 - s) / s) / Real.pi) + Real.sqrt (2 * ((1 - t) / t) / Real.pi) -
        Real.sqrt (2 * |1 / s - 1 / t| / Real.pi)) / 4 := by
    rw [hIs, hIt, hIst] at hsum; linarith
  rw [hval, mul_div_assoc', mul_sub, mul_add,
    hfactor ((1 - s) / s) (div_nonneg (by linarith) hs0.le),
    hfactor ((1 - t) / t) (div_nonneg (by linarith) ht0.le),
    hfactor |1 / s - 1 / t| (abs_nonneg _)]
  unfold K
  ring

private noncomputable def gKern (M y : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) (max 0 y), gaussianPDFReal 0 1 (u / M)

private lemma gKern_nonneg (M y : ℝ) : 0 ≤ gKern M y :=
  setIntegral_nonneg measurableSet_Ioo fun u _ => gaussianPDFReal_nonneg 0 1 (u / M)

private lemma gaussianPDFReal_0_1_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

private lemma continuous_gaussianPDFReal_div (M : ℝ) :
    Continuous (fun u : ℝ => gaussianPDFReal 0 1 (u / M)) := by
  unfold gaussianPDFReal
  fun_prop

private lemma continuous_gKern (M : ℝ) : Continuous (gKern M) := by
  have heq : gKern M = fun y => ∫ u in (0 : ℝ)..(max 0 y), gaussianPDFReal 0 1 (u / M) := by
    ext y
    rw [intervalIntegral.integral_of_le (le_max_left 0 y), integral_Ioc_eq_integral_Ioo]
    rfl
  rw [heq]
  exact (intervalIntegral.continuous_primitive (fun a b =>
    (continuous_gaussianPDFReal_div M).intervalIntegrable a b) 0).comp
    (continuous_const.max continuous_id)

private lemma gKern_le (M y : ℝ) :
    gKern M y ≤ (Real.sqrt (2 * Real.pi))⁻¹ * max 0 y := by
  unfold gKern
  have hint : IntegrableOn (fun u : ℝ => gaussianPDFReal 0 1 (u / M)) (Ioo 0 (max 0 y)) := by
    refine (integrableOn_const (C := (Real.sqrt (2 * Real.pi))⁻¹)
      (hs := measure_Ioo_lt_top.ne)).mono'
      (continuous_gaussianPDFReal_div M).measurable.aestronglyMeasurable ?_
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact gaussianPDFReal_0_1_le _
  calc ∫ u in Ioo (0 : ℝ) (max 0 y), gaussianPDFReal 0 1 (u / M)
    _ ≤ ∫ _ in Ioo (0 : ℝ) (max 0 y), (Real.sqrt (2 * Real.pi))⁻¹ := by
      refine setIntegral_mono_on hint
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo ?_
      intro u _; exact gaussianPDFReal_0_1_le _
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * max 0 y := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (le_max_left 0 y), sub_zero, mul_comm]

private lemma tendsto_gKern (y : ℝ) :
    Tendsto (fun M : ℝ => gKern M y) atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * max 0 y)) := by
  have hlim : ∫ _ in Ioo (0 : ℝ) (max 0 y), (Real.sqrt (2 * Real.pi))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * max 0 y := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (le_max_left 0 y), sub_zero, mul_comm]
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Real.sqrt (2 * Real.pi))⁻¹) ?_ ?_
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
  · exact Filter.Eventually.of_forall fun M =>
      (continuous_gaussianPDFReal_div M).measurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun M => ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact gaussianPDFReal_0_1_le _
  · refine ae_of_all _ fun u => ?_
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hdiv : Tendsto (fun M : ℝ => u / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp : Tendsto (fun M : ℝ => Real.exp (-((u / M) ^ 2) / 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun M : ℝ => -((u / M) ^ 2) / 2) atTop (𝓝 0) := by
        simpa using ((hdiv.pow 2).neg).div_const 2
      have h1 : Tendsto (fun M : ℝ => Real.exp (-((u / M) ^ 2) / 2)) atTop (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto.comp h0
      simpa using h1
    simpa using tendsto_const_nhds.mul hexp

private lemma bridge_prob_eq_integral {s t M : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) :
    M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω} =
      ∫ ω, gKern M (min (Q0 s ω) (Q0 t ω)) ∂P0 := by
  set Y : Ω0 → ℝ := fun ω => min (Q0 s ω) (Q0 t ω)
  have hYm : Measurable Y := (measurable_Q0 s).min (measurable_Q0 t)
  have hind : IndepFun Z0 Y P0 := indepFun_Z0_min_Q0 hs0 hs1 ht0 ht1
  have hprod : P0.map (fun ω => (Z0 ω, Y ω)) = (gaussianReal 0 1).prod (P0.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map measurable_Z0.aemeasurable hYm.aemeasurable).mp hind,
      hasLaw_Z0.map_eq]
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ M * p.1 < p.2}
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)
  have hpre : {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω} =
      (fun ω => (Z0 ω, Y ω)) ⁻¹' E := by
    ext ω; simp [E, Y]
  have hmeas_eq : P0 {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω} =
      ∫⁻ ω, ENNReal.ofReal (gKern M (Y ω) / M) ∂P0 := by
    rw [hpre, ← Measure.map_apply (measurable_Z0.prodMk hYm) hEm, hprod,
      Measure.prod_apply_symm hEm, lintegral_map (measurable_measure_prodMk_right hEm) hYm]
    refine lintegral_congr fun ω => ?_
    have hslice : (fun z => (z, Y ω)) ⁻¹' E = Ioo 0 (Y ω / M) := by
      ext z; simp only [mem_preimage, E, mem_ofPred_eq, mem_Ioo, lt_div_iff₀' hM]
    rw [hslice, gaussianReal_apply_eq_integral 0 one_ne_zero]
    congr 1
    by_cases hy : Y ω ≤ 0
    · have h1 : Ioo (0 : ℝ) (Y ω / M) = ∅ := Ioo_eq_empty (by
        have : Y ω / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy hM.le
        linarith)
      have h2 : max 0 (Y ω) = 0 := max_eq_left hy
      simp [gKern, h1, h2]
    · push Not at hy
      unfold gKern
      rw [max_eq_right hy.le]
      have h4 : ∫ u in Ioo (0 : ℝ) (Y ω), gaussianPDFReal 0 1 (u / M) =
          M * ∫ z in Ioo (0 : ℝ) (Y ω / M), gaussianPDFReal 0 1 z := by
        have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Y ω)
          (f := fun z => gaussianPDFReal 0 1 z) (inv_ne_zero hM.ne')
        simp only [mul_zero, inv_mul_eq_div, inv_inv, smul_eq_mul] at h
        rw [intervalIntegral.integral_of_le hy.le,
          intervalIntegral.integral_of_le (div_nonneg hy.le hM.le),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
        exact h
      rw [h4, mul_div_cancel_left₀ _ hM.ne']
  have hint_g : Integrable (fun ω => gKern M (Y ω)) P0 := by
    have hint_s : Integrable (fun ω => (Real.sqrt (2 * Real.pi))⁻¹ * |Q0 s ω|) P0 :=
      (((hasGaussianLaw_Q0 s).integrable).norm).const_mul _
    refine hint_s.mono' ((continuous_gKern M).measurable.comp hYm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (gKern_nonneg M _)]
    calc gKern M (Y ω)
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * max 0 (Y ω) := gKern_le M (Y ω)
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |Q0 s ω| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
  rw [Measure.real, hmeas_eq, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => div_nonneg (gKern_nonneg M _) hM.le)
    (hint_g.div_const M).aestronglyMeasurable, integral_div]
  dsimp only [Y]
  field_simp [hM.ne']

private lemma bridge_prob_le_K {s t M : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) :
    M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω} ≤ K s t := by
  rw [bridge_prob_eq_integral hs0 hs1 ht0 ht1 hM, ← integral_max_zero_min_Q0 hs0 hs1 ht0 ht1,
    ← integral_const_mul]
  have hint_rhs : Integrable (fun ω => (Real.sqrt (2 * Real.pi))⁻¹ * max 0 (min (Q0 s ω) (Q0 t ω))) P0 := by
    have hint_s : Integrable (fun ω => |Q0 s ω|) P0 :=
      ((hasGaussianLaw_Q0 s).integrable).norm
    have hmeas : Measurable (fun ω => (Real.sqrt (2 * Real.pi))⁻¹ * max 0 (min (Q0 s ω) (Q0 t ω))) :=
      measurable_const.mul (measurable_const.max ((measurable_Q0 s).min (measurable_Q0 t)))
    refine (hint_s.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))) (by positivity)
  have hint_lhs : Integrable (fun ω => gKern M (min (Q0 s ω) (Q0 t ω))) P0 := by
    refine hint_rhs.mono' ((continuous_gKern M).measurable.comp ((measurable_Q0 s).min (measurable_Q0 t))).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (gKern_nonneg M _)]
    exact gKern_le M _
  exact integral_mono hint_lhs hint_rhs (fun ω => gKern_le M _)

private lemma tendsto_bridge_prob {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun M : ℝ => M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω})
      atTop (𝓝 (K s t)) := by
  have hev : (fun M : ℝ => M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 t ω}) =ᶠ[atTop]
      (fun M : ℝ => ∫ ω, gKern M (min (Q0 s ω) (Q0 t ω)) ∂P0) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact bridge_prob_eq_integral hs0 hs1 ht0 ht1 hM
  rw [tendsto_congr' hev, ← integral_max_zero_min_Q0 hs0 hs1 ht0 ht1, ← integral_const_mul]
  have hint_dom : Integrable (fun ω => (Real.sqrt (2 * Real.pi))⁻¹ * |Q0 s ω|) P0 :=
    (((hasGaussianLaw_Q0 s).integrable).norm).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => (Real.sqrt (2 * Real.pi))⁻¹ * |Q0 s ω|) ?_ ?_ hint_dom ?_
  · exact Filter.Eventually.of_forall fun M =>
      ((continuous_gKern M).measurable.comp ((measurable_Q0 s).min (measurable_Q0 t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun M => ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (gKern_nonneg M _)]
    exact (gKern_le M _).trans (mul_le_mul_of_nonneg_left
      (max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))) (by positivity))
  · exact ae_of_all _ fun ω => tendsto_gKern _

/-! ### Part 5: Fubini, occupation symmetry, and main disproof -/

private noncomputable def occI (I : Set ℝ) (x : ℝ) (ω : Ω0) : ℝ :=
  volume.real {t : ℝ | t ∈ I ∧ x * t * W0 1 ω < W0 t.toNNReal ω}

private lemma measurable_occI {I : Set ℝ} (hI : MeasurableSet I) (x : ℝ) :
    Measurable (occI I x) := by
  set E : Set (ℝ × Ω0) := {p : ℝ × Ω0 | p.1 ∈ I ∧ x * p.1 * W0 1 p.2 < W0 p.1.toNNReal p.2}
  have hEm : MeasurableSet E :=
    (hI.preimage measurable_fst).inter
      (measurableSet_lt
        ((measurable_const.mul measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd))
        measurable_W0_joint)
  have heq : occI I x = fun ω => (volume ((fun t => (t, ω)) ⁻¹' E)).toReal := rfl
  rw [heq]
  exact (measurable_measure_prodMk_right hEm).ennreal_toReal

private lemma occI_nonneg (I : Set ℝ) (x : ℝ) (ω : Ω0) : 0 ≤ occI I x ω := ENNReal.toReal_nonneg

private lemma occI_le_volume {I : Set ℝ} (hI : volume I ≠ ∞) (x : ℝ) (ω : Ω0) :
    occI I x ω ≤ volume.real I :=
  ENNReal.toReal_mono hI (measure_mono fun _ ht => ht.1)

private lemma Ioo_quarter_union_ae :
    (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4) 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have hsub : (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4) 1) \ Ioo 0 1 = ∅ := by
      ext t
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot ⟨h1, by linarith⟩
      · exact hnot ⟨by linarith, h2⟩
    rw [hsub, measure_empty]
  · have hsub : Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4) 1) ⊆ {1 / 4} := by
      intro t ⟨⟨h0, h1⟩, hnot⟩
      simp only [mem_union, mem_Ioo, not_or] at hnot
      simp only [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot.1 ⟨h0, hlt⟩
      · exact hnot.2 ⟨hgt, h1⟩
    exact measure_mono_null hsub (measure_singleton (1 / 4 : ℝ))

private lemma occupation_eq_occI_Ioo (x : ℝ) (ω : Ω0) :
    OMA.S_mo_340130.occupation W0 x ω = occI (Ioo 0 1) x ω := by
  unfold OMA.S_mo_340130.occupation occI Measure.real
  congr 1
  refine measure_congr ?_
  have h1 : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc 0 1 := Ioo_ae_eq_Icc
  filter_upwards [h1] with t ht
  exact propext (and_congr_left' (iff_of_eq ht.symm))

private lemma occupation_split_quarter (x : ℝ) (ω : Ω0) :
    OMA.S_mo_340130.occupation W0 x ω = occI (Ioo 0 (1 / 4)) x ω + occI (Ioo (1 / 4) 1) x ω := by
  rw [occupation_eq_occI_Ioo]
  unfold occI Measure.real
  set S : Set ℝ := {t : ℝ | x * t * W0 1 ω < W0 t.toNNReal ω}
  have hSm : MeasurableSet S :=
    measurableSet_lt ((measurable_const.mul measurable_id).mul measurable_const)
      (measurable_W0_joint.comp (measurable_id.prodMk measurable_const))
  set S1 : Set ℝ := {t : ℝ | t ∈ Ioo (0 : ℝ) (1 / 4) ∧ x * t * W0 1 ω < W0 t.toNNReal ω}
  set S2 : Set ℝ := {t : ℝ | t ∈ Ioo (1 / 4 : ℝ) 1 ∧ x * t * W0 1 ω < W0 t.toNNReal ω}
  have hU : (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4) 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := Ioo_quarter_union_ae
  have hcong : ({t : ℝ | t ∈ Ioo 0 1 ∧ x * t * W0 1 ω < W0 t.toNNReal ω} : Set ℝ) =ᵐ[volume]
      (S1 ∪ S2 : Set ℝ) := by
    filter_upwards [hU] with t ht
    have hiff : t ∈ (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4) 1 : Set ℝ) ↔ t ∈ Ioo (0 : ℝ) 1 := iff_of_eq ht
    exact propext ⟨fun ⟨h1, h2⟩ => by
        rcases hiff.mpr h1 with ha | hb
        · exact Or.inl ⟨ha, h2⟩
        · exact Or.inr ⟨hb, h2⟩,
      fun h => by
        rcases h with ⟨ha, h2⟩ | ⟨hb, h2⟩
        · exact ⟨hiff.mp (Or.inl ha), h2⟩
        · exact ⟨hiff.mp (Or.inr hb), h2⟩⟩
  rw [measure_congr hcong, measure_union]
  · rw [ENNReal.toReal_add]
    · exact ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    · exact ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
  · exact Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.1.2, h2.1.1]
  · exact measurableSet_Ioo.inter hSm

private lemma occupation_negΩ_ae (x : ℝ) :
    ∀ᵐ ω ∂P0, OMA.S_mo_340130.occupation W0 x (negΩ ω) = 1 - OMA.S_mo_340130.occupation W0 x ω := by
  set Eeq : Set (ℝ × Ω0) := {p : ℝ × Ω0 | p.1 ∈ Ioo 0 1 ∧ W0 p.1.toNNReal p.2 = x * p.1 * W0 1 p.2}
  have hEeq_m : MeasurableSet Eeq :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_W0_joint
        ((measurable_const.mul measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd)))
  have hzero_slice : ∀ t ∈ Ioo (0 : ℝ) 1,
      P0 {ω : Ω0 | W0 t.toNNReal ω = x * t * W0 1 ω} = 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hW := W0_isBrownianReal
    have hI : HasGaussianLaw (fun ω => ({1, t.toNNReal} : Finset ℝ≥0).restrict (W0 · ω)) P0 :=
      hW.isGaussianProcess.hasGaussianLaw {1, t.toNNReal}
    let L : (({1, t.toNNReal} : Finset ℝ≥0) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun f => f ⟨t.toNNReal, by simp⟩ - x * t * f ⟨1, by simp⟩
        map_add' := fun _ _ => by simp; ring
        map_smul' := fun _ _ => by simp; ring
        cont :=
          (continuous_apply (⟨t.toNNReal, by simp⟩ : ({1, t.toNNReal} : Finset ℝ≥0)) :
              Continuous fun f : ({1, t.toNNReal} : Finset ℝ≥0) → ℝ => f ⟨t.toNNReal, by simp⟩).sub
            (continuous_const.mul
              (continuous_apply (⟨1, by simp⟩ : ({1, t.toNNReal} : Finset ℝ≥0)))) }
    have hG : HasGaussianLaw (fun ω => W0 t.toNNReal ω - x * t * W0 1 ω) P0 := by
      have hmap := hI.map_of_measurable L L.continuous.measurable
      have hfun : (L ∘ fun ω => ({1, t.toNNReal} : Finset ℝ≥0).restrict (W0 · ω)) =
          fun ω => W0 t.toNNReal ω - x * t * W0 1 ω := rfl
      rwa [hfun] at hmap
    have hmt : MemLp (W0 t.toNNReal) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hm1 : MemLp (W0 1) 2 P0 := (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hvar_pos : 0 < Var[fun ω => W0 t.toNNReal ω - x * t * W0 1 ω; P0] := by
      rw [variance_fun_sub hmt (hm1.const_mul _),
        ← covariance_self (measurable_W0_eval _).aemeasurable,
        ← covariance_self ((measurable_W0_eval _).const_mul _).aemeasurable,
        covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_right,
        hW.covariance_fun_eval, hW.covariance_fun_eval, hW.covariance_fun_eval,
        min_self, min_self]
      have hmin : min (t.toNNReal : ℝ) ((1 : ℝ≥0) : ℝ) = t := by
        rw [Real.coe_toNNReal t ht0.le, NNReal.coe_one, min_eq_left ht1.le]
      rw [NNReal.coe_min, hmin, Real.coe_toNNReal t ht0.le, NNReal.coe_one]
      have hid : t - 2 * (x * t * t) + x * t * (x * t * 1) =
          t * (1 - t) + (1 - x) ^ 2 * t ^ 2 := by ring
      rw [hid]
      nlinarith [sq_nonneg (1 - x), sq_nonneg t]
    have hne : (Var[fun ω => W0 t.toNNReal ω - x * t * W0 1 ω; P0]).toNNReal ≠ 0 := by
      intro h0
      have : (Var[fun ω => W0 t.toNNReal ω - x * t * W0 1 ω; P0] : ℝ) ≤ 0 :=
        Real.toNNReal_eq_zero.mp h0
      linarith
    have hmap := hG.map_eq_gaussianReal
    have hnull : P0 {ω : Ω0 | W0 t.toNNReal ω - x * t * W0 1 ω = 0} = 0 := by
      have hpre : {ω : Ω0 | W0 t.toNNReal ω - x * t * W0 1 ω = 0} =
          (fun ω => W0 t.toNNReal ω - x * t * W0 1 ω) ⁻¹' {0} := rfl
      have hfm : Measurable (fun ω => W0 t.toNNReal ω - x * t * W0 1 ω) :=
        (measurable_W0_eval _).sub (measurable_const.mul (measurable_W0_eval _))
      rw [hpre, ← Measure.map_apply hfm (measurableSet_singleton 0), hmap]
      have := nullSingletonClass_gaussianReal (μ := ∫ ω, (W0 t.toNNReal ω - x * t * W0 1 ω) ∂P0) hne
      exact measure_singleton 0
    convert hnull using 2
    ext ω; simp [sub_eq_zero]
  have hprod0 : (volume.prod P0) Eeq = 0 := by
    rw [Measure.prod_apply hEeq_m]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hEeq_m) |>.mpr ?_
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have : Prod.mk t ⁻¹' Eeq = {ω : Ω0 | W0 t.toNNReal ω = x * t * W0 1 ω} := by
        ext ω; simp [Eeq, ht.1, ht.2]
      dsimp only [Pi.zero_apply]
      rw [this]; exact hzero_slice t ht
    · have : Prod.mk t ⁻¹' Eeq = ∅ := by
        ext ω
        simp only [mem_preimage, Eeq, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact ht h.1
      dsimp only [Pi.zero_apply]
      rw [this, measure_empty]
  have hae0 : ∀ᵐ ω ∂P0, volume {t : ℝ | t ∈ Ioo 0 1 ∧ W0 t.toNNReal ω = x * t * W0 1 ω} = 0 := by
    rw [Measure.prod_apply_symm hEeq_m] at hprod0
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hEeq_m)).mp hprod0
  filter_upwards [hae0] with ω hω
  rw [occupation_eq_occI_Ioo, occupation_eq_occI_Ioo]
  unfold occI Measure.real
  set A := {t : ℝ | t ∈ Ioo 0 1 ∧ x * t * W0 1 ω < W0 t.toNNReal ω}
  set B := {t : ℝ | t ∈ Ioo 0 1 ∧ W0 t.toNNReal ω < x * t * W0 1 ω}
  set C := {t : ℝ | t ∈ Ioo 0 1 ∧ W0 t.toNNReal ω = x * t * W0 1 ω}
  have hneg_eq : {t : ℝ | t ∈ Ioo 0 1 ∧ x * t * W0 1 (negΩ ω) < W0 t.toNNReal (negΩ ω)} = B := by
    ext t; simp only [B, mem_ofPred_eq, W0_negΩ]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hneg_eq]
  have hBm : MeasurableSet B :=
    measurableSet_Ioo.inter
      (measurableSet_lt (measurable_W0_joint.comp (measurable_id.prodMk measurable_const))
        ((measurable_const.mul measurable_id).mul measurable_const))
  have hAB : (A ∪ B : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : (A ∪ B) \ Ioo 0 1 = ∅ := by
        ext t
        simp only [Set.mem_sdiff, mem_union, A, B, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, h⟩ <;> exact h h1
      rw [hsub, measure_empty]
    · have hdiff : Ioo (0 : ℝ) 1 \ (A ∪ B) ⊆ C := by
        intro t ⟨ht, hnot⟩
        simp only [mem_union, A, B, mem_ofPred_eq, not_or, not_and, not_lt] at hnot
        exact ⟨ht, le_antisymm (hnot.1 ht) (hnot.2 ht)⟩
      exact measure_mono_null hdiff hω
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t h1 h2 => lt_asymm h1.2 h2.2
  have hsum : volume A + volume B = volume (Ioo (0 : ℝ) 1) := by
    rw [← measure_union hdisj hBm, measure_congr hAB]
  have hvol1 : (volume (Ioo (0 : ℝ) 1)).toReal = 1 := by simp [Real.volume_Ioo]
  have hA_fin : volume A ≠ ∞ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
  have hB_fin : volume B ≠ ∞ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
  have htoReal : (volume A).toReal + (volume B).toReal = 1 := by
    rw [← ENNReal.toReal_add hA_fin hB_fin, hsum, hvol1]
  linarith

private lemma integral_symm_eq_two_mul_pos {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_symm : ∀ u, f (1 - u) = f u) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C) (x : ℝ) :
    ∫ ω, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 =
      2 * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hocc_m : Measurable (OMA.S_mo_340130.occupation W0 x) := by
    have : OMA.S_mo_340130.occupation W0 x = occI (Ioo 0 1) x := funext (occupation_eq_occI_Ioo x)
    rw [this]; exact measurable_occI measurableSet_Ioo x
  have hint : Integrable (fun ω => f (OMA.S_mo_340130.occupation W0 x ω)) P0 :=
    (integrable_const C).mono' (hf_meas.comp hocc_m).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC _)
  set Spos : Set Ω0 := {ω | 0 < Z0 ω}
  set Sneg : Set Ω0 := {ω | Z0 ω < 0}
  have hSpos_m : MeasurableSet Spos := measurableSet_lt measurable_const measurable_Z0
  have hSneg_m : MeasurableSet Sneg := measurableSet_lt measurable_Z0 measurable_const
  have hZ0_zero : P0 {ω | Z0 ω = 0} = 0 := by
    have hpre : {ω | Z0 ω = 0} = Z0 ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply measurable_Z0 (measurableSet_singleton 0), hasLaw_Z0.map_eq]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have hsplit : (Spos ∪ Sneg : Set Ω0) =ᵐ[P0] univ := by
    rw [ae_eq_univ]
    have hsub : (Spos ∪ Sneg)ᶜ ⊆ {ω | Z0 ω = 0} := by
      intro ω hω
      simp only [mem_compl_iff, mem_union, Spos, Sneg, mem_ofPred_eq, not_or, not_lt] at hω
      exact le_antisymm hω.1 hω.2
    exact measure_mono_null hsub hZ0_zero
  have hdisj : Disjoint Spos Sneg := Set.disjoint_left.mpr fun ω h1 h2 =>
    lt_asymm (show 0 < Z0 ω from h1) (show Z0 ω < 0 from h2)
  have htot : ∫ ω, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 =
      (∫ ω in Spos, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0) +
      (∫ ω in Sneg, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hsplit,
      setIntegral_union hdisj hSneg_m hint.integrableOn hint.integrableOn]
  have hneg_eq : ∫ ω in Sneg, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 =
      ∫ ω in Spos, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 := by
    have hmp : MeasurePreserving negΩ P0 P0 := ⟨measurable_negΩ, P0_map_negΩ⟩
    have hinv : Function.Involutive negΩ := fun ω => by ext i; simp [negΩ]
    have hemb : MeasurableEmbedding negΩ :=
      (MeasurableEquiv.mk hinv.toPerm measurable_negΩ measurable_negΩ).measurableEmbedding
    have hpre : negΩ ⁻¹' Spos = Sneg := by
      ext ω; simp only [mem_preimage, Spos, Sneg, mem_ofPred_eq, Z0_negΩ, Left.neg_pos_iff]
    have hstep1 : ∫ ω in Sneg, f (OMA.S_mo_340130.occupation W0 x ω) ∂P0 =
        ∫ ω in Sneg, f (OMA.S_mo_340130.occupation W0 x (negΩ ω)) ∂P0 := by
      refine setIntegral_congr_ae hSneg_m ?_
      filter_upwards [occupation_negΩ_ae x] with ω hω _
      rw [hω, hf_symm]
    rw [hstep1, ← hpre]
    exact hmp.setIntegral_preimage_emb hemb (fun ω => f (OMA.S_mo_340130.occupation W0 x ω)) Spos
  linarith

private lemma fubini_occI_one {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo 0 1)
    {M : ℝ} (_hM : 0 < M) :
    M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, occI I (M + 1) ω ∂P0 =
      ∫ s in I, M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 s ω} := by
  set E : Set (ℝ × Ω0) :=
    {p : ℝ × Ω0 | 0 < Z0 p.2 ∧ (M + 1) * p.1 * W0 1 p.2 < W0 p.1.toNNReal p.2}
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_Z0.comp measurable_snd)).inter
      (measurableSet_lt
        ((measurable_const.mul measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd))
        measurable_W0_joint)
  have hI_fin : volume I < ∞ := lt_of_le_of_lt (measure_mono hI_sub) measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hI_fin⟩
  have hind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) ((volume.restrict I).prod P0) :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hLHS : ∫ ω in {ω : Ω0 | 0 < Z0 ω}, occI I (M + 1) ω ∂P0 =
      ∫ ω, (∫ t in I, E.indicator (fun _ => (1 : ℝ)) (t, ω)) ∂P0 := by
    rw [← integral_indicator (measurableSet_lt measurable_const measurable_Z0)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hZ : 0 < Z0 ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω0 | 0 < Z0 ω} from hZ)]
      dsimp only
      unfold occI
      have hset : {t : ℝ | t ∈ I ∧ (M + 1) * t * W0 1 ω < W0 t.toNNReal ω} =
          {t : ℝ | (M + 1) * t * W0 1 ω < W0 t.toNNReal ω} ∩ I := by ext t; exact and_comm
      rw [hset]
      have hSm : MeasurableSet {t : ℝ | (M + 1) * t * W0 1 ω < W0 t.toNNReal ω} :=
        measurableSet_lt ((measurable_const.mul measurable_id).mul measurable_const)
          (measurable_W0_joint.comp (measurable_id.prodMk measurable_const))
      have hind_eq : Set.EqOn (fun t => E.indicator (fun _ => (1 : ℝ)) (t, ω))
          ({t : ℝ | (M + 1) * t * W0 1 ω < W0 t.toNNReal ω}.indicator (fun _ => (1 : ℝ))) I := by
        intro t _; simp [Set.indicator, E, hZ]
      rw [setIntegral_congr_fun hI_m hind_eq, setIntegral_indicator hSm, setIntegral_const,
        smul_eq_mul, mul_one, Set.inter_comm]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω0 | 0 < Z0 ω} from hZ)]
      dsimp only
      have h0 : ∀ t, E.indicator (fun _ => (1 : ℝ)) (t, ω) = 0 := fun t => by simp [Set.indicator, E, hZ]
      simp [h0]
  rw [hLHS, ← integral_prod_symm _ hind_int, integral_prod _ hind_int, ← integral_const_mul]
  refine setIntegral_congr_fun hI_m fun s hs => ?_
  have hs0 : 0 < s := (hI_sub hs).1
  have hslice_eq : (fun ω => E.indicator (fun _ => (1 : ℝ)) (s, ω)) =
      {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 s ω}.indicator (fun _ => (1 : ℝ)) := by
    ext ω
    simp only [Set.indicator, E, mem_ofPred_eq, and_self]
    have hiff : (M + 1) * s * W0 1 ω < W0 s.toNNReal ω ↔ M * Z0 ω < Q0 s ω := by
      unfold Z0 Q0
      rw [lt_div_iff₀ hs0]
      constructor <;> intro h <;> linarith
    simp [hiff]
  rw [hslice_eq, integral_indicator, setIntegral_const, smul_eq_mul, mul_one]
  exact (measurableSet_lt measurable_const measurable_Z0).inter
    ((measurableSet_lt (measurable_const.mul measurable_Z0) (measurable_Q0 s)).inter
     (measurableSet_lt (measurable_const.mul measurable_Z0) (measurable_Q0 s)))

private lemma fubini_occI_two {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo 0 1)
    {M : ℝ} (_hM : 0 < M) :
    M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, (occI I (M + 1) ω) ^ 2 ∂P0 =
      ∫ p in I ×ˢ I, M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 p.1 ω ∧ M * Z0 ω < Q0 p.2 ω} := by
  set E : Set ((ℝ × ℝ) × Ω0) :=
    {q | 0 < Z0 q.2 ∧ (M + 1) * q.1.1 * W0 1 q.2 < W0 q.1.1.toNNReal q.2 ∧
      (M + 1) * q.1.2 * W0 1 q.2 < W0 q.1.2.toNNReal q.2}
  have hEm : MeasurableSet E := by
    have hZ : MeasurableSet {q : (ℝ × ℝ) × Ω0 | 0 < Z0 q.2} :=
      measurableSet_lt measurable_const (measurable_Z0.comp measurable_snd)
    have h1 : MeasurableSet {q : (ℝ × ℝ) × Ω0 | (M + 1) * q.1.1 * W0 1 q.2 < W0 q.1.1.toNNReal q.2} :=
      measurableSet_lt
        ((measurable_const.mul (measurable_fst.comp measurable_fst)).mul
          ((measurable_W0_eval 1).comp measurable_snd))
        (measurable_W0_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h2 : MeasurableSet {q : (ℝ × ℝ) × Ω0 | (M + 1) * q.1.2 * W0 1 q.2 < W0 q.1.2.toNNReal q.2} :=
      measurableSet_lt
        ((measurable_const.mul (measurable_snd.comp measurable_fst)).mul
          ((measurable_W0_eval 1).comp measurable_snd))
        (measurable_W0_joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hZ.inter (h1.inter h2)
  have hI_fin : volume I < ∞ := lt_of_le_of_lt (measure_mono hI_sub) measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hI_fin⟩
  set μI2 : Measure (ℝ × ℝ) := (volume.restrict I).prod (volume.restrict I)
  have hind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) (μI2.prod P0) :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hLHS : ∫ ω in {ω : Ω0 | 0 < Z0 ω}, (occI I (M + 1) ω) ^ 2 ∂P0 =
      ∫ ω, (∫ p, E.indicator (fun _ => (1 : ℝ)) (p, ω) ∂μI2) ∂P0 := by
    rw [← integral_indicator (measurableSet_lt measurable_const measurable_Z0)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hZ : 0 < Z0 ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω0 | 0 < Z0 ω} from hZ)]
      dsimp only
      set S : Set ℝ := {t : ℝ | (M + 1) * t * W0 1 ω < W0 t.toNNReal ω}
      have hSm : MeasurableSet S :=
        measurableSet_lt ((measurable_const.mul measurable_id).mul measurable_const)
          (measurable_W0_joint.comp (measurable_id.prodMk measurable_const))
      have hprod_ind : (fun p : ℝ × ℝ => E.indicator (fun _ => (1 : ℝ)) (p, ω)) =
          fun p => S.indicator (fun _ => (1 : ℝ)) p.1 * S.indicator (fun _ => (1 : ℝ)) p.2 := by
        ext ⟨s, t⟩
        simp only [Set.indicator, E, S, mem_ofPred_eq, hZ, true_and]
        split_ifs <;> simp_all
      rw [hprod_ind, integral_prod_mul, ← sq]
      congr 1
      unfold occI
      have hset : {t : ℝ | t ∈ I ∧ (M + 1) * t * W0 1 ω < W0 t.toNNReal ω} = S ∩ I := by
        ext t; exact and_comm
      rw [hset, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
      simp_rw [Measure.real]
      rw [Measure.restrict_apply hSm]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω0 | 0 < Z0 ω} from hZ)]
      dsimp only
      have h0 : ∀ p, E.indicator (fun _ => (1 : ℝ)) (p, ω) = 0 := fun p => by simp [Set.indicator, E, hZ]
      simp [h0]
  rw [hLHS, ← integral_prod_symm _ hind_int, integral_prod _ hind_int, ← integral_const_mul]
  change ∫ p : ℝ × ℝ, M * ∫ ω, E.indicator (fun _ => (1 : ℝ)) (p, ω) ∂P0 ∂μI2 =
    ∫ p : ℝ × ℝ in I ×ˢ I, M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 p.1 ω ∧ M * Z0 ω < Q0 p.2 ω}
  have hμeq : μI2 = volume.restrict (I ×ˢ I) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hμeq]
  refine setIntegral_congr_fun (hI_m.prod hI_m) fun p hp => ?_
  have hs0 : 0 < p.1 := (hI_sub hp.1).1
  have ht0 : 0 < p.2 := (hI_sub hp.2).1
  have hslice_eq : (fun ω => E.indicator (fun _ => (1 : ℝ)) (p, ω)) =
      {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 p.1 ω ∧ M * Z0 ω < Q0 p.2 ω}.indicator (fun _ => (1 : ℝ)) := by
    ext ω
    simp only [Set.indicator, E, mem_ofPred_eq]
    have hiff1 : (M + 1) * p.1 * W0 1 ω < W0 p.1.toNNReal ω ↔ M * Z0 ω < Q0 p.1 ω := by
      unfold Z0 Q0; rw [lt_div_iff₀ hs0]; constructor <;> intro h <;> linarith
    have hiff2 : (M + 1) * p.2 * W0 1 ω < W0 p.2.toNNReal ω ↔ M * Z0 ω < Q0 p.2 ω := by
      unfold Z0 Q0; rw [lt_div_iff₀ ht0]; constructor <;> intro h <;> linarith
    simp [hiff1, hiff2]
  rw [hslice_eq, integral_indicator, setIntegral_const, smul_eq_mul, mul_one]
  exact (measurableSet_lt measurable_const measurable_Z0).inter
    ((measurableSet_lt (measurable_const.mul measurable_Z0) (measurable_Q0 p.1)).inter
     (measurableSet_lt (measurable_const.mul measurable_Z0) (measurable_Q0 p.2)))

private lemma tendsto_occI_one {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo 0 1) :
    Tendsto (fun M : ℝ => M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, occI I (M + 1) ω ∂P0)
      atTop (𝓝 (∫ s in I, K s s)) := by
  have hev : (fun M : ℝ => M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, occI I (M + 1) ω ∂P0) =ᶠ[atTop]
      (fun M : ℝ => ∫ s in I, M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 s ω ∧ M * Z0 ω < Q0 s ω}) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact fubini_occI_one hI_m hI_sub hM
  rw [tendsto_congr' hev]
  have hK_int : IntegrableOn (fun s => K s s) I := by
    have h1 := (integrableOn_sqrt_one_sub_div zero_lt_one le_rfl).mono_set hI_sub
    have h2 : IntegrableOn (fun s => (1 / (2 * Real.pi)) * Real.sqrt ((1 - s) / s)) I :=
      h1.const_mul (1 / (2 * Real.pi))
    refine MeasureTheory.IntegrableOn.congr_fun h2 ?_ hI_m
    intro s _; unfold K; simp; ring
  refine tendsto_integral_filter_of_dominated_convergence (fun s => K s s) ?_ ?_ hK_int ?_
  · refine Filter.Eventually.of_forall fun M => ?_
    set E : Set (ℝ × Ω0) :=
      {p : ℝ × Ω0 | 0 < Z0 p.2 ∧ M * Z0 p.2 < Q0 p.1 p.2 ∧ M * Z0 p.2 < Q0 p.1 p.2}
    have hEm : MeasurableSet E := by
      have hQ_m : Measurable (fun p : ℝ × Ω0 => Q0 p.1 p.2) :=
        (measurable_W0_joint.sub ((measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd))).div
          measurable_fst
      exact (measurableSet_lt measurable_const (measurable_Z0.comp measurable_snd)).inter
        ((measurableSet_lt (measurable_const.mul (measurable_Z0.comp measurable_snd)) hQ_m).inter
         (measurableSet_lt (measurable_const.mul (measurable_Z0.comp measurable_snd)) hQ_m))
    exact ((measurable_measure_prodMk_left hEm).ennreal_toReal.const_mul M).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    refine ae_restrict_of_forall_mem hI_m fun s hs => ?_
    have hs' := hI_sub hs
    rw [Real.norm_of_nonneg (mul_nonneg hM.le (show 0 ≤ P0.real _ from ENNReal.toReal_nonneg))]
    exact bridge_prob_le_K hs'.1 hs'.2 hs'.1 hs'.2 hM
  · refine ae_restrict_of_forall_mem hI_m fun s hs => ?_
    have hs' := hI_sub hs
    exact tendsto_bridge_prob hs'.1 hs'.2 hs'.1 hs'.2

private lemma tendsto_occI_two {I : Set ℝ} (hI_m : MeasurableSet I) (hI_sub : I ⊆ Ioo 0 1) :
    Tendsto (fun M : ℝ => M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, (occI I (M + 1) ω) ^ 2 ∂P0)
      atTop (𝓝 (∫ p in I ×ˢ I, K p.1 p.2)) := by
  have hev : (fun M : ℝ => M * ∫ ω in {ω : Ω0 | 0 < Z0 ω}, (occI I (M + 1) ω) ^ 2 ∂P0) =ᶠ[atTop]
      (fun M : ℝ => ∫ p in I ×ˢ I, M * P0.real {ω : Ω0 | 0 < Z0 ω ∧ M * Z0 ω < Q0 p.1 ω ∧ M * Z0 ω < Q0 p.2 ω}) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact fubini_occI_two hI_m hI_sub hM
  rw [tendsto_congr' hev]
  have hK_int : IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2) (I ×ˢ I) :=
    (integrableOn_K zero_lt_one le_rfl).mono_set (Set.prod_mono hI_sub hI_sub)
  refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ => K p.1 p.2) ?_ ?_ hK_int ?_
  · refine Filter.Eventually.of_forall fun M => ?_
    set E : Set ((ℝ × ℝ) × Ω0) :=
      {q | 0 < Z0 q.2 ∧ M * Z0 q.2 < Q0 q.1.1 q.2 ∧ M * Z0 q.2 < Q0 q.1.2 q.2}
    have hQ1 : Measurable (fun q : (ℝ × ℝ) × Ω0 => Q0 q.1.1 q.2) :=
      ((measurable_W0_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
        ((measurable_fst.comp measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd))).div
          (measurable_fst.comp measurable_fst)
    have hQ2 : Measurable (fun q : (ℝ × ℝ) × Ω0 => Q0 q.1.2 q.2) :=
      ((measurable_W0_joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
        ((measurable_snd.comp measurable_fst).mul ((measurable_W0_eval 1).comp measurable_snd))).div
          (measurable_snd.comp measurable_fst)
    have hEm : MeasurableSet E :=
      (measurableSet_lt measurable_const (measurable_Z0.comp measurable_snd)).inter
        ((measurableSet_lt (measurable_const.mul (measurable_Z0.comp measurable_snd)) hQ1).inter
         (measurableSet_lt (measurable_const.mul (measurable_Z0.comp measurable_snd)) hQ2))
    exact ((measurable_measure_prodMk_left hEm).ennreal_toReal.const_mul M).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    refine ae_restrict_of_forall_mem (hI_m.prod hI_m) fun p hp => ?_
    have h1 := hI_sub hp.1
    have h2 := hI_sub hp.2
    rw [Real.norm_of_nonneg (mul_nonneg hM.le (show 0 ≤ P0.real _ from ENNReal.toReal_nonneg))]
    exact bridge_prob_le_K h1.1 h1.2 h2.1 h2.2 hM
  · refine ae_restrict_of_forall_mem (hI_m.prod hI_m) fun p hp => ?_
    have h1 := hI_sub hp.1
    have h2 := hI_sub hp.2
    exact tendsto_bridge_prob h1.1 h1.2 h2.1 h2.2

private lemma integral_K_diag_Ioo (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ s in Ioo (0 : ℝ) a, K s s = G a / (2 * Real.pi) := by
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) a, K s s = (1 / (2 * Real.pi)) * Real.sqrt ((1 - s) / s) := by
    intro s _; unfold K; simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_Ioo_sqrt_one_sub_div ha0 ha1]
  ring

private lemma integral_K_diag_quarter_one :
    ∫ s in Ioo (1 / 4 : ℝ) 1, K s s = (G 1 - G (1 / 4)) / (2 * Real.pi) := by
  have h1 := integral_K_diag_Ioo 1 zero_lt_one le_rfl
  have h2 := integral_K_diag_Ioo (1 / 4) (by norm_num) (by norm_num)
  have hint : IntegrableOn (fun s => K s s) (Ioo 0 1) := by
    have h : IntegrableOn (fun s => (1 / (2 * Real.pi)) * Real.sqrt ((1 - s) / s)) (Ioo 0 1) :=
      (integrableOn_sqrt_one_sub_div zero_lt_one le_rfl).const_mul (1 / (2 * Real.pi))
    refine MeasureTheory.IntegrableOn.congr_fun h (fun s _ => by unfold K; simp; ring) measurableSet_Ioo
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 4)) (Ioo (1 / 4) 1) :=
    Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1]
  have hadd : (∫ s in Ioo (0 : ℝ) (1 / 4), K s s) + (∫ s in Ioo (1 / 4 : ℝ) 1, K s s) =
      ∫ s in Ioo (0 : ℝ) 1, K s s := by
    rw [← setIntegral_union hdisj measurableSet_Ioo
      (hint.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      (hint.mono_set (Ioo_subset_Ioo_left (by norm_num))),
      setIntegral_congr_set Ioo_quarter_union_ae]
  rw [h1, h2] at hadd
  rw [sub_div]
  linarith

private lemma exists_M_neg :
    ∃ M : ℝ, 0 < M ∧
      ∫ ω, (6 * (OMA.S_mo_340130.occupation W0 (M + 1) ω) ^ 2 *
          (1 - OMA.S_mo_340130.occupation W0 (M + 1) ω) ^ 2 -
        OMA.S_mo_340130.occupation W0 (M + 1) ω *
          (1 - OMA.S_mo_340130.occupation W0 (M + 1) ω)) ∂P0 < 0 := by
  set I1 : Set ℝ := Ioo (0 : ℝ) (1 / 4)
  set I2 : Set ℝ := Ioo (1 / 4 : ℝ) 1
  set I0 : Set ℝ := Ioo (0 : ℝ) 1
  have hI1_sub : I1 ⊆ I0 := Ioo_subset_Ioo_right (by norm_num)
  have hI2_sub : I2 ⊆ I0 := Ioo_subset_Ioo_left (by norm_num)
  have hT_u2 := tendsto_occI_two measurableSet_Ioo (Subset.refl I0)
  have hT_u1_sq := tendsto_occI_two measurableSet_Ioo hI1_sub
  have hT_u1 := tendsto_occI_one measurableSet_Ioo hI1_sub
  have hT_u2_lin := tendsto_occI_one measurableSet_Ioo hI2_sub
  -- Combine into the linear combination
  set rhsInt : ℝ → ℝ := fun M =>
    (-7 / 8 : ℝ) * (M * ∫ ω in {ω | 0 < Z0 ω}, (occI I0 (M + 1) ω) ^ 2 ∂P0) +
    (25 / 4 : ℝ) * (M * ∫ ω in {ω | 0 < Z0 ω}, (occI I1 (M + 1) ω) ^ 2 ∂P0) +
    (-15 / 16 : ℝ) * (M * ∫ ω in {ω | 0 < Z0 ω}, occI I1 (M + 1) ω ∂P0) +
    (M * ∫ ω in {ω | 0 < Z0 ω}, occI I2 (M + 1) ω ∂P0)
  set Llim : ℝ :=
    (-7 / 8 : ℝ) * (∫ p in I0 ×ˢ I0, K p.1 p.2) +
    (25 / 4 : ℝ) * (∫ p in I1 ×ˢ I1, K p.1 p.2) +
    (-15 / 16 : ℝ) * (∫ s in I1, K s s) +
    (∫ s in I2, K s s)
  have hTend : Tendsto rhsInt atTop (𝓝 Llim) :=
    (((hT_u2.const_mul (-7 / 8 : ℝ)).add (hT_u1_sq.const_mul (25 / 4 : ℝ))).add
      (hT_u1.const_mul (-15 / 16 : ℝ))).add hT_u2_lin
  have hLlim_val : Llim = (Real.pi - 3 * Real.sqrt 3) / (64 * Real.pi) := by
    have hK0 : ∫ p in I0 ×ˢ I0, K p.1 p.2 = 1 / 12 := by
      rw [integral_prod_K zero_lt_one le_rfl, G_one, Real.sqrt_one]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]; ring
    have hK1 : ∫ p in I1 ×ˢ I1, K p.1 p.2 = Real.sqrt 3 / (32 * Real.pi) := by
      rw [integral_prod_K (by norm_num) (by norm_num), G_quarter,
        show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]; ring
    have hD1 : ∫ s in I1, K s s = (Real.sqrt 3 / 4 + Real.pi / 6) / (2 * Real.pi) := by
      rw [integral_K_diag_Ioo (1 / 4) (by norm_num) (by norm_num), G_quarter]
    have hD2 : ∫ s in I2, K s s = (Real.pi / 2 - (Real.sqrt 3 / 4 + Real.pi / 6)) / (2 * Real.pi) := by
      rw [integral_K_diag_quarter_one, G_one, G_quarter]
    dsimp [Llim]
    rw [hK0, hK1, hD1, hD2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hLlim_neg : Llim < 0 := by
    rw [hLlim_val]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h4sq : (4 : ℝ) < 3 * Real.sqrt 3 := by
      have : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hev_neg : ∀ᶠ M : ℝ in atTop, rhsInt M < 0 :=
    hTend.eventually (gt_mem_nhds hLlim_neg)
  obtain ⟨M, hM_pos, hM_neg⟩ := (eventually_gt_atTop (0 : ℝ)).and hev_neg |>.exists
  refine ⟨M, hM_pos, ?_⟩
  set f : ℝ → ℝ := fun u => 6 * u ^ 2 * (1 - u) ^ 2 - u * (1 - u)
  have hf_symm : ∀ u, f (1 - u) = f u := fun u => by dsimp [f]; ring
  -- Bound f on [0, 1] by clamping isn't even needed if we use occupation ∈ [0, 1],
  -- wait: `integral_symm_eq_two_mul_pos` asks for global bound on `f`; use `f (clamp01 u)`!
  set f0 : ℝ → ℝ := fun u => f (clamp01 u)
  have hf0_meas : Measurable f0 :=
    ((by unfold f; fun_prop : Continuous f).comp continuous_clamp01).measurable
  have hf0_symm : ∀ u, f0 (1 - u) = f0 u := by
    intro u
    dsimp [f0]
    have hcl : clamp01 (1 - u) = 1 - clamp01 u := by
      by_cases h0 : u ≤ 0
      · rw [clamp01_eq_zero h0, clamp01_eq_one (by linarith)]; ring
      · push Not at h0
        by_cases h1 : u ≤ 1
        · rw [clamp01_eq_self h0.le h1, clamp01_eq_self (by linarith) (by linarith)]
        · push Not at h1
          rw [clamp01_eq_one h1.le, clamp01_eq_zero (by linarith)]; ring
    rw [hcl, hf_symm]
  have hf0_bdd : ∃ C, ∀ u, |f0 u| ≤ C := by
    refine ⟨10, fun u => ?_⟩
    have hc0 : 0 ≤ clamp01 u := clamp01_nonneg u
    have hc1 : clamp01 u ≤ 1 := clamp01_le_one u
    have hprod0 : 0 ≤ clamp01 u * (1 - clamp01 u) := mul_nonneg hc0 (by linarith)
    have hprod1 : clamp01 u * (1 - clamp01 u) ≤ 1 := by nlinarith
    have hid : f0 u = 6 * (clamp01 u * (1 - clamp01 u)) ^ 2 - clamp01 u * (1 - clamp01 u) := by
      dsimp [f0, f]; ring
    rw [hid, abs_le]
    constructor <;> nlinarith
  have hf_eq : ∀ ω, f (OMA.S_mo_340130.occupation W0 (M + 1) ω) =
      f0 (OMA.S_mo_340130.occupation W0 (M + 1) ω) := by
    intro ω
    dsimp [f0]
    have h0 : 0 ≤ OMA.S_mo_340130.occupation W0 (M + 1) ω := ENNReal.toReal_nonneg
    have h1 : OMA.S_mo_340130.occupation W0 (M + 1) ω ≤ 1 := by
      rw [occupation_eq_occI_Ioo]
      have := occI_le_volume (I := Ioo (0 : ℝ) 1) measure_Ioo_lt_top.ne (M + 1) ω
      simpa [Real.volume_real_Ioo_of_le zero_le_one] using this
    rw [clamp01_eq_self h0 h1]
  simp_rw [show ∀ ω, 6 * (OMA.S_mo_340130.occupation W0 (M + 1) ω) ^ 2 *
      (1 - OMA.S_mo_340130.occupation W0 (M + 1) ω) ^ 2 -
      OMA.S_mo_340130.occupation W0 (M + 1) ω *
      (1 - OMA.S_mo_340130.occupation W0 (M + 1) ω) = f0 (OMA.S_mo_340130.occupation W0 (M + 1) ω)
    from hf_eq]
  rw [integral_symm_eq_two_mul_pos hf0_meas hf0_symm hf0_bdd (M + 1)]
  suffices hpos_neg : ∫ ω in {ω : Ω0 | 0 < Z0 ω},
      f0 (OMA.S_mo_340130.occupation W0 (M + 1) ω) ∂P0 < 0 by linarith
  have hpt : ∀ ω, f0 (OMA.S_mo_340130.occupation W0 (M + 1) ω) ≤
      (-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
      (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
      (-15 / 16 : ℝ) * occI I1 (M + 1) ω +
      occI I2 (M + 1) ω := by
    intro ω
    rw [← hf_eq ω, occupation_split_quarter (M + 1) ω]
    have h01 : occI I0 (M + 1) ω = occI I1 (M + 1) ω + occI I2 (M + 1) ω := by
      rw [← occupation_eq_occI_Ioo, occupation_split_quarter]
    rw [h01]
    have hu1_lo : 0 ≤ occI I1 (M + 1) ω := occI_nonneg _ _ _
    have hu1_hi : occI I1 (M + 1) ω ≤ 1 / 4 := by
      have := occI_le_volume (I := I1) measure_Ioo_lt_top.ne (M + 1) ω
      simpa [I1, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] using this
    have hu2_lo : 0 ≤ occI I2 (M + 1) ω := occI_nonneg _ _ _
    have hu2_hi : occI I2 (M + 1) ω ≤ 3 / 4 := by
      have := occI_le_volume (I := I2) measure_Ioo_lt_top.ne (M + 1) ω
      have hvol : volume.real I2 = 3 / 4 := by
        simp [I2]; norm_num
      linarith
    exact poly_ineq hu1_lo hu1_hi hu2_lo hu2_hi
  have hint_occ : ∀ I : Set ℝ, MeasurableSet I → I ⊆ I0 →
      IntegrableOn (occI I (M + 1)) {ω : Ω0 | 0 < Z0 ω} P0 ∧
      IntegrableOn (fun ω => (occI I (M + 1) ω) ^ 2) {ω : Ω0 | 0 < Z0 ω} P0 := by
    intro I hIm hIsub
    have hIfin : volume I ≠ ∞ := ne_top_of_le_ne_top (measure_Ioo_lt_top (μ := volume)).ne (measure_mono hIsub)
    have hle1 : ∀ ω, occI I (M + 1) ω ≤ 1 := fun ω => by
      have h1 := occI_le_volume hIfin (M + 1) ω
      have h2 : volume.real I ≤ 1 := by
        have := ENNReal.toReal_mono (measure_Ioo_lt_top (μ := volume)).ne (measure_mono hIsub)
        simpa [Measure.real, I0, Real.volume_Ioo] using this
      exact h1.trans h2
    constructor
    · exact (integrableOn_const (C := (1 : ℝ))).mono' (measurable_occI hIm (M + 1)).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (occI_nonneg _ _ _)]; exact hle1 ω)
    · exact (integrableOn_const (C := (1 : ℝ))).mono'
        ((measurable_occI hIm (M + 1)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [occI_nonneg I (M + 1) ω, hle1 ω])
  have hI0_int := hint_occ I0 measurableSet_Ioo (Subset.refl I0)
  have hI1_int := hint_occ I1 measurableSet_Ioo hI1_sub
  have hI2_int := hint_occ I2 measurableSet_Ioo hI2_sub
  have hint_lhs : IntegrableOn (fun ω => f0 (OMA.S_mo_340130.occupation W0 (M + 1) ω))
      {ω : Ω0 | 0 < Z0 ω} P0 := by
    obtain ⟨C, hC⟩ := hf0_bdd
    have hocc_m : Measurable (OMA.S_mo_340130.occupation W0 (M + 1)) := by
      have : OMA.S_mo_340130.occupation W0 (M + 1) = occI I0 (M + 1) :=
        funext (occupation_eq_occI_Ioo (M + 1))
      rw [this]; exact measurable_occI measurableSet_Ioo (M + 1)
    exact (integrableOn_const (C := C)).mono'
      (hf0_meas.comp hocc_m).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC _)
  have hterm1 : IntegrableOn (fun ω => (-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2) {ω : Ω0 | 0 < Z0 ω} P0 :=
    hI0_int.2.const_mul _
  have hterm2 : IntegrableOn (fun ω => (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2) {ω : Ω0 | 0 < Z0 ω} P0 :=
    hI1_int.2.const_mul _
  have hterm3 : IntegrableOn (fun ω => (-15 / 16 : ℝ) * occI I1 (M + 1) ω) {ω : Ω0 | 0 < Z0 ω} P0 :=
    hI1_int.1.const_mul _
  have hterm4 : IntegrableOn (fun ω => occI I2 (M + 1) ω) {ω : Ω0 | 0 < Z0 ω} P0 :=
    hI2_int.1
  have hsum12 : IntegrableOn (fun ω => (-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
      (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2) {ω : Ω0 | 0 < Z0 ω} P0 := hterm1.add hterm2
  have hsum123 : IntegrableOn (fun ω => (-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
      (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
      (-15 / 16 : ℝ) * occI I1 (M + 1) ω) {ω : Ω0 | 0 < Z0 ω} P0 := hsum12.add hterm3
  have hint_rhs : IntegrableOn (fun ω =>
      (-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
      (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
      (-15 / 16 : ℝ) * occI I1 (M + 1) ω +
      occI I2 (M + 1) ω) {ω : Ω0 | 0 < Z0 ω} P0 := hsum123.add hterm4
  have hle_int := integral_mono hint_lhs hint_rhs hpt
  have hrhs_eq : M * ∫ ω in {ω : Ω0 | 0 < Z0 ω},
      ((-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
        (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
        (-15 / 16 : ℝ) * occI I1 (M + 1) ω +
        occI I2 (M + 1) ω) ∂P0 = rhsInt M := by
    rw [integral_add hsum123 hterm4, integral_add hsum12 hterm3, integral_add hterm1 hterm2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp [rhsInt]
    ring
  have hmul_neg : M * ∫ ω in {ω : Ω0 | 0 < Z0 ω},
      ((-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
        (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
        (-15 / 16 : ℝ) * occI I1 (M + 1) ω +
        occI I2 (M + 1) ω) ∂P0 < 0 := by
    rw [hrhs_eq]; exact hM_neg
  have hrhs_neg : ∫ ω in {ω : Ω0 | 0 < Z0 ω},
      ((-7 / 8 : ℝ) * (occI I0 (M + 1) ω) ^ 2 +
        (25 / 4 : ℝ) * (occI I1 (M + 1) ω) ^ 2 +
        (-15 / 16 : ℝ) * occI I1 (M + 1) ω +
        occI I2 (M + 1) ω) ∂P0 < 0 :=
    pos_iff_neg_of_mul_neg hmul_neg |>.mp hM_pos
  exact lt_of_le_of_lt hle_int hrhs_neg

private noncomputable def P0Lift.{u} : Measure (ULift.{u} Ω0) :=
  P0.map ULift.up

private instance instIsProbabilityMeasureP0Lift.{u} : IsProbabilityMeasure (P0Lift.{u}) :=
  Measure.isProbabilityMeasure_map measurable_up.aemeasurable

private noncomputable def W0Lift.{u} (t : ℝ≥0) (ω : ULift.{u} Ω0) : ℝ := W0 t ω.down

private lemma W0Lift_isBrownianReal.{u} : IsBrownianReal W0Lift.{u} P0Lift.{u} where
  hasLaw I := by
    have hW := W0_isBrownianReal.hasLaw I
    have hm : Measurable (fun ω : ULift.{u} Ω0 => I.restrict (W0Lift.{u} · ω)) :=
      measurable_pi_lambda _ fun t => (measurable_W0_eval t.1).comp measurable_down
    refine ⟨hm.aemeasurable, ?_⟩
    have hcomp : (fun ω : ULift.{u} Ω0 => I.restrict (W0Lift.{u} · ω)) ∘ ULift.up =
        (fun ω : Ω0 => I.restrict (W0 · ω)) := rfl
    rw [P0Lift, Measure.map_map hm measurable_up, hcomp]
    exact hW.map_eq
  cont := Filter.Eventually.of_forall fun ω => W0_continuous ω.down

end MO340130Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340130.main) := by
  intro hmain
  obtain ⟨M, _, hneg⟩ := MO340130Disproof.exists_M_neg
  obtain ⟨y, hy, hlawLift⟩ := hmain MO340130Disproof.P0Lift MO340130Disproof.W0Lift
    MO340130Disproof.W0Lift_isBrownianReal (M + 1)
  have hlaw : HasLaw (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1)) (betaMeasure y y)
      MO340130Disproof.P0 := by
    have hocc_m : Measurable (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1)) := by
      have : OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) =
          MO340130Disproof.occI (Ioo 0 1) (M + 1) :=
        funext (MO340130Disproof.occupation_eq_occI_Ioo (M + 1))
      rw [this]; exact MO340130Disproof.measurable_occI measurableSet_Ioo (M + 1)
    refine ⟨hocc_m.aemeasurable, ?_⟩
    have hmap : Measure.map (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ∘ ULift.down)
        MO340130Disproof.P0Lift = betaMeasure y y := hlawLift.map_eq
    rw [MO340130Disproof.P0Lift,
      Measure.map_map (hocc_m.comp measurable_down) measurable_up] at hmap
    exact hmap
  have h1 : ∫ ω, OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω *
      (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ∂MO340130Disproof.P0 =
      ∫ u, u * (1 - u) ∂(betaMeasure y y) :=
    hlaw.integral_comp (f := fun u : ℝ => u * (1 - u)) (by fun_prop)
  have h2 : ∫ ω, (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 *
      (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 ∂MO340130Disproof.P0 =
      ∫ u, u ^ 2 * (1 - u) ^ 2 ∂(betaMeasure y y) :=
    hlaw.integral_comp (f := fun u : ℝ => u ^ 2 * (1 - u) ^ 2) (by fun_prop)
  have hocc_m : Measurable (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1)) := by
    have : OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) =
        MO340130Disproof.occI (Ioo 0 1) (M + 1) :=
      funext (MO340130Disproof.occupation_eq_occI_Ioo (M + 1))
    rw [this]; exact MO340130Disproof.measurable_occI measurableSet_Ioo (M + 1)
  have hocc_bdd : ∀ ω, 0 ≤ OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω ∧
      OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω ≤ 1 := by
    intro ω
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [MO340130Disproof.occupation_eq_occI_Ioo]
    have := MO340130Disproof.occI_le_volume (I := Ioo (0 : ℝ) 1)
      measure_Ioo_lt_top.ne (M + 1) ω
    simpa [Real.volume_real_Ioo_of_le zero_le_one] using this
  have hint1 : Integrable (fun ω => OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω *
      (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω)) MO340130Disproof.P0 :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      have ⟨h0, h1⟩ := hocc_bdd ω
      rw [Real.norm_of_nonneg (mul_nonneg h0 (by linarith))]; nlinarith)
  have hint2 : Integrable (fun ω => 6 * (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 *
      (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2) MO340130Disproof.P0 :=
    (integrable_const (6 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      have ⟨h0, h1⟩ := hocc_bdd ω
      set u := OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω
      have hu : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 := ⟨mul_nonneg h0 (by linarith), by nlinarith⟩
      have hsq : u ^ 2 * (1 - u) ^ 2 = (u * (1 - u)) ^ 2 := by ring
      rw [Real.norm_of_nonneg (by positivity), mul_assoc, hsq]
      nlinarith [hu.1, hu.2])
  have hsplit : ∫ ω, (6 * (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 *
        (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 -
      OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω *
        (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω)) ∂MO340130Disproof.P0 =
      6 * (∫ u, u ^ 2 * (1 - u) ^ 2 ∂(betaMeasure y y)) -
        ∫ u, u * (1 - u) ∂(betaMeasure y y) := by
    rw [integral_sub hint2 hint1, h1]
    have hmul : ∫ ω, 6 * (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 *
        (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 ∂MO340130Disproof.P0 =
        6 * ∫ ω, (OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 *
          (1 - OMA.S_mo_340130.occupation MO340130Disproof.W0 (M + 1) ω) ^ 2 ∂MO340130Disproof.P0 := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [hmul, h2]
  have hbeta := MO340130Disproof.beta_moment_ineq hy
  linarith

