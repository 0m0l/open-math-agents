import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Twisted Twice-Smoothed Perron Identity and Pole Bound

Proves `H2` of `...H4.R1.H1.R1.H2.R1.H1.R1` via Fourier inversion
(`Continuous.fourierInv_fourier_eq`) and `MeasureTheory.integral_tsum` with
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
-/

open scoped BigOperators FourierTransform
open ArithmeticFunction Complex MeasureTheory Filter

namespace TwistedPerron2

/-- Laplace transform `∫_{0}^∞ e^{-z u} du = 1 / z` for `Re z > 0`. -/
private lemma integral_Ioi_exp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * u) = 1 / z := by
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hz
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 / z) * Complex.exp (-z * x)) (Complex.exp (-z * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (-z) * (x : ℂ)) (-z) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ))) (Complex.exp (-z * u) * (-z)) u :=
      (Complex.hasDerivAt_exp _).comp u h1
    exact (h2.const_mul (-(1 / z))).congr_deriv (by field_simp [hz_ne])
  have htend : Tendsto (fun x : ℝ => -(1 / z) * Complex.exp (-z * (x : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖-(1 / z) * Complex.exp (-z * (x : ℂ))‖) =
        fun x : ℝ => ‖-(1 / z)‖ * Real.exp (-z.re * x) := by
      funext x
      rw [norm_mul, Complex.norm_exp]
      congr 2; simp
    rw [hnorm]
    have hexp : Tendsto (fun x : ℝ => Real.exp (-z.re * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hz) tendsto_id)
    simpa using hexp.const_mul ‖-(1 / z)‖
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0
    refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Complex.norm_exp]; simp
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Twice-smoothed Perron kernel via Fourier inversion. -/
private lemma perron2_kernel (y σ : ℝ) (hy : 0 < y) (hσ : 0 < σ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (y : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) =
    if 1 ≤ y then (((1 / 2 : ℝ) * (1 - y⁻¹) ^ 2 : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun w =>
    if 0 ≤ w then (((1 / 2 : ℝ) * (1 - Real.exp (-w)) ^ 2 * Real.exp (-σ * w) : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    refine continuous_if_le continuous_const continuous_id ?_ ?_ ?_
    · fun_prop
    · exact continuous_const.continuousOn
    · intro w hw; rw [← hw]; simp
  have hf_int : Integrable f volume := by
    have hpos : IntegrableOn f (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun w : ℝ => Real.exp (-σ * w)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.2 hσ) 0
      refine hdom.mono' hf_cont.aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun w hw => ?_))
      have hw0 : 0 ≤ w := (Set.mem_Ioi.1 hw).le
      simp only [f, if_pos hw0, Complex.norm_real, Real.norm_eq_abs]
      have h2 : (1 - Real.exp (-w)) ^ 2 ≤ 1 := by
        have he0 : 0 < Real.exp (-w) := Real.exp_pos _
        have he1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.exp_pos (-σ * w)]
    have hneg : IntegrableOn f (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun w hw => ?_) measurableSet_Iic
      by_cases h0 : w = 0
      · simp [f, h0]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push_neg; exact lt_of_le_of_ne this h0
        simp [f, hlt]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hFT : ∀ ξ : ℝ,
      (𝓕 f) ξ = 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew0 : (fun w : ℝ => Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I) • f w) =
        fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w := by
      funext w; rw [smul_eq_mul]; congr 2; push_cast; ring
    rw [hrew0]
    have hzero : ∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      by_cases h0 : w = 0
      · simp [f, h0]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push_neg; exact lt_of_le_of_ne this h0
        simp [f, hlt]
    have hsplit : ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w =
        (∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) +
        (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) := by
      have hint_e : Integrable (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) volume := by
        refine hf_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
        rw [norm_mul, show -2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ) = ↑(-2 * Real.pi * w * ξ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_e.integrableOn hint_e.integrableOn]
    rw [hsplit, hzero, zero_add]
    let s : ℂ := (σ : ℂ) + Complex.I * (2 * Real.pi * ξ)
    have hs_re : 0 < s.re := by simp [s, hσ]
    have hs1_re : 0 < (s + 1).re := by simp [s]; linarith
    have hs2_re : 0 < (s + 2).re := by simp [s]; linarith
    have hrew : Set.EqOn (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w)
        (fun w : ℝ => (1 / 2 : ℂ) * (Complex.exp (-s * w) - 2 * Complex.exp (-(s + 1) * w) + Complex.exp (-(s + 2) * w)))
        (Set.Ioi 0) := by
      intro w hw
      simp only [f, if_pos (Set.mem_Ioi.1 hw).le]
      push_cast
      have h1 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * Complex.exp (-(σ : ℂ) * (w : ℂ)) =
          Complex.exp (-s * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [s]; push_cast; ring
      have h2 : Complex.exp (-s * (w : ℂ)) * Complex.exp (-(w : ℂ)) = Complex.exp (-(s + 1) * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h3 : Complex.exp (-s * (w : ℂ)) * Complex.exp (-(w : ℂ)) ^ 2 = Complex.exp (-(s + 2) * (w : ℂ)) := by
        rw [sq, ← mul_assoc, h2, ← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-2 * Real.pi * Complex.I * ↑w * ↑ξ) *
            (1 / 2 * (1 - Complex.exp (-↑w)) ^ 2 * Complex.exp (-↑σ * ↑w))
          = (1 / 2 : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * ↑w * ↑ξ) * Complex.exp (-(↑σ) * ↑w)) *
              (1 - 2 * Complex.exp (-↑w) + Complex.exp (-↑w) ^ 2) := by ring
        _ = (1 / 2 : ℂ) * (Complex.exp (-s * ↑w) - 2 * (Complex.exp (-s * ↑w) * Complex.exp (-↑w)) +
              Complex.exp (-s * ↑w) * Complex.exp (-↑w) ^ 2) := by rw [h1]; ring
        _ = _ := by rw [h2, h3]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
    have hint0 : IntegrableOn (fun w : ℝ => Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
    have hint1 : IntegrableOn (fun w : ℝ => Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs1_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
    have hint2 : IntegrableOn (fun w : ℝ => Complex.exp (-(s + 2) * (w : ℂ))) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs2_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
    have hint1m : IntegrableOn (fun w : ℝ => 2 * Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      hint1.const_mul 2
    have h01 : IntegrableOn (fun w : ℝ => Complex.exp (-s * (w : ℂ)) - 2 * Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      hint0.sub hint1m
    rw [integral_add h01 hint2, integral_sub hint0 hint1m, integral_const_mul,
      integral_Ioi_exp_neg_mul hs_re, integral_Ioi_exp_neg_mul hs1_re, integral_Ioi_exp_neg_mul hs2_re]
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by simp [h] at hs1_re
    have hs2 : s + 2 ≠ 0 := fun h => by simp [h] at hs2_re
    change (1 / 2 : ℂ) * (1 / s - 2 * (1 / (s + 1)) + 1 / (s + 2)) = 1 / (s * (s + 1) * (s + 2))
    field_simp [hs0, hs1, hs2]; ring
  have hFT_int : Integrable (𝓕 f) volume := by
    have hcont : Continuous (𝓕 f) := by
      have : (𝓕 f) = fun ξ : ℝ => 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) := funext hFT
      rw [this]
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      have hne : ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2) ≠ 0 := by
        have h0 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h2 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero (mul_ne_zero h0 h1) h2
      exact continuousAt_const.div (by fun_prop) hne
    let C : ℝ := 1 / (σ * min 1 ((2 * Real.pi) ^ 2))
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hFT ξ, norm_div, norm_one, norm_mul, norm_mul]
    have h0 : σ ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ := by
      calc σ ≤ |((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    have h12 : 1 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
      have h1sq : 1 + (2 * Real.pi * ξ) ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have hle : ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ ≤
          ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)]
    have hmin_pos : 0 < min 1 ((2 * Real.pi) ^ 2) := lt_min one_pos (by positivity)
    have hlow : min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : min 1 ((2 * Real.pi) ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ]
    have hden_ge : σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
      calc σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)
          = σ * (min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) := by ring
        _ ≤ σ * (1 + (2 * Real.pi * ξ) ^ 2) := mul_le_mul_of_nonneg_left hlow hσ.le
        _ ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
              (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖) :=
            mul_le_mul h0 h12 (by positivity) (norm_nonneg _)
        _ = _ := by ring
    calc 1 / (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖)
        ≤ 1 / (σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = C * (1 + ξ ^ 2)⁻¹ := by dsimp [C]; field_simp
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFT_int) (Real.log y)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hinv' : ∫ ξ : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * Real.log y * ξ) /
        (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
         ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
         ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) = f (Real.log y) := by
    convert hinv using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [smul_eq_mul, hFT ξ, div_eq_mul_inv, one_div]; congr 2; push_cast; ring
  have hchg : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp (Complex.I * u * Real.log y) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) =
      f (Real.log y) := by
    have hmul := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * u * Real.log y) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)))
      (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hmul
    have hrew : (fun ξ : ℝ => Complex.exp (Complex.I * ↑(2 * Real.pi * ξ) * Real.log y) /
          (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) *
           ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 1) *
           ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 2))) =
        fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * Real.log y * ξ) /
          (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
           ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
           ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) := by
      funext ξ; push_cast; congr 1; congr 1; ring
    rw [hrew, hinv'] at hmul
    rw [hmul]; simp [Complex.real_smul, one_div]
  have hy_mul : (y : ℂ) ^ (σ : ℂ) * f (Real.log y) =
      if 1 ≤ y then (((1 / 2 : ℝ) * (1 - y⁻¹) ^ 2 : ℝ) : ℂ) else 0 := by
    by_cases hy1 : 1 ≤ y
    · simp only [f, if_pos (Real.log_nonneg hy1), if_pos hy1]
      rw [← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul]
      congr 1
      rw [Real.exp_neg, Real.exp_log hy, Real.rpow_def_of_pos hy]
      have : Real.exp (Real.log y * σ) * Real.exp (-σ * Real.log y) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      calc Real.exp (Real.log y * σ) * ((1 / 2 : ℝ) * (1 - y⁻¹) ^ 2 * Real.exp (-σ * Real.log y))
          = (1 / 2 : ℝ) * (1 - y⁻¹) ^ 2 * (Real.exp (Real.log y * σ) * Real.exp (-σ * Real.log y)) := by ring
        _ = (1 / 2 : ℝ) * (1 - y⁻¹) ^ 2 := by rw [this, mul_one]
    · have hly0 : ¬(0 ≤ Real.log y) := by push_neg; exact Real.log_neg hy (by linarith)
      simp [f, if_neg hly0, if_neg hy1]
  rw [← hy_mul, ← hchg, mul_left_comm ((y : ℂ) ^ (σ : ℂ))]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hycpow : (y : ℂ) ^ ((σ : ℂ) + Complex.I * u) = (y : ℂ) ^ (σ : ℂ) * Complex.exp (Complex.I * u * Real.log y) := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hy.ne')]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1; ring
  dsimp only; rw [hycpow]; ring

/-- Part 1: Twisted twice-smoothed Perron identity for `ψ_{2, t}(x)`. -/
lemma perron2_twisted_psi2 (x σ t : ℝ) (hx : 1 ≤ x) (hσ1 : 1 < σ) :
    ((1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ) ^ 2) =
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (-deriv riemannZeta ((σ : ℂ) + Complex.I * (u + t)) /
          riemannZeta ((σ : ℂ) + Complex.I * (u + t))) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) := by
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  let term : ℕ → ℝ → ℂ := fun n u =>
    if n = 0 then 0 else
      ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2 *
        ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))
  have htsum_eq : ∀ u : ℝ,
      (-deriv riemannZeta ((σ : ℂ) + Complex.I * (u + t)) /
        riemannZeta ((σ : ℂ) + Complex.I * (u + t))) *
        (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
          (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) =
      ∑' n : ℕ, term n u := by
    intro u
    have hre : 1 < ((σ : ℂ) + Complex.I * ((u + t : ℝ) : ℂ)).re := by simp [hσ1]
    rw [show (u : ℂ) + (t : ℂ) = ((u + t : ℝ) : ℂ) from (Complex.ofReal_add u t).symm]
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
    unfold LSeries
    rw [← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [term, LSeries.term, hn]
    · simp only [term, LSeries.term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
      have hnpow : (n : ℂ) ^ ((σ : ℂ) + Complex.I * ((u + t : ℝ) : ℂ)) =
          (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) * (n : ℂ) ^ (Complex.I * t) := by
        rw [← Complex.cpow_add _ _ hnC]; congr 1; push_cast; ring
      have hnin : ((n : ℂ) ^ (Complex.I * t))⁻¹ = (n : ℂ) ^ (-Complex.I * t) := by
        rw [← Complex.cpow_neg]; congr 1; ring
      have hcp : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) =
          (x : ℂ) ^ 2 * ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
        have hx2 : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) = (x : ℂ) ^ 2 * (x : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
          rw [add_comm ((σ : ℂ) + Complex.I * u) 2, Complex.cpow_add _ _ hxC, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_cast, Complex.cpow_natCast]
        have hdiv : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) =
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
          rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hnC,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hx0 hn_pos).ne'),
            ← Complex.exp_sub, ← Complex.ofReal_log hx0.le, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log (div_pos hx0 hn_pos).le,
            Real.log_div hx0.ne' hn_pos.ne']
          congr 1; push_cast; ring
        rw [hx2, mul_div_assoc, hdiv]
      rw [hnpow, div_eq_mul_inv ((Λ n : ℝ) : ℂ), mul_inv, hnin]
      calc ((Λ n : ℝ) : ℂ) * (((n : ℂ) ^ ((σ : ℂ) + Complex.I * u))⁻¹ * (n : ℂ) ^ (-Complex.I * t)) *
            (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))
          = ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
            ((x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u)) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) := by
              rw [div_eq_mul_inv ((x : ℂ) ^ _)]; ring
        _ = _ := by rw [hcp]; ring
  have hterm_norm : ∀ n : ℕ, ∀ u : ℝ,
      ‖term n u‖ ≤ (if n = 0 then 0 else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹ := by
    intro n u
    by_cases hn : n = 0
    · simp [term, hn]
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), show (-Complex.I * (t : ℂ)).re = 0 by simp,
        Real.rpow_zero, mul_one,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx0 hn_pos),
        show ((σ : ℂ) + Complex.I * u).re = σ by simp,
        Real.div_rpow hx0.le hn_pos.le, norm_mul, norm_mul]
      have h0 : 1 ≤ ‖(σ : ℂ) + Complex.I * u‖ := by
        calc (1 : ℝ) ≤ σ := hσ1.le
          _ ≤ |((σ : ℂ) + Complex.I * u).re| := by simp [le_abs_self]
          _ ≤ _ := Complex.abs_re_le_norm _
      have h12 : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖ := by
        have h1sq : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
        have hle : ‖(σ : ℂ) + Complex.I * u + 1‖ ≤ ‖(σ : ℂ) + Complex.I * u + 2‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
        nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * u + 1)]
      have hden : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖ := by
        calc 1 + u ^ 2 = 1 * (1 + u ^ 2) := (one_mul _).symm
          _ ≤ ‖(σ : ℂ) + Complex.I * u‖ * (‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖) :=
              mul_le_mul h0 h12 (by positivity) (norm_nonneg _)
          _ = _ := by ring
      have hx_pow : x ^ 2 * x ^ σ = x ^ (σ + 2) := by
        rw [show σ + 2 = σ + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hx0, Real.rpow_natCast]; ring
      calc Λ n * x ^ 2 * (x ^ σ / (n : ℝ) ^ σ) /
            (‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖)
          ≤ Λ n * x ^ 2 * (x ^ σ / (n : ℝ) ^ σ) / (1 + u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹ := by
            rw [← hx_pow]; ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (term n) volume := by
    intro n
    by_cases hn : n = 0
    · simp only [term, if_pos hn]; exact aestronglyMeasurable_const
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hcont : Continuous (fun u : ℝ =>
          ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2 *
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        have hne : ((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2) ≠ 0 := by
          have h0 : (σ : ℂ) + Complex.I * u ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have h1 : (σ : ℂ) + Complex.I * u + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have h2 : (σ : ℂ) + Complex.I * u + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          exact mul_ne_zero (mul_ne_zero h0 h1) h2
        have hcp : ContinuousAt (fun w : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * w)) u := by
          have hd : DifferentiableAt ℂ (fun z : ℂ => ((x / (n : ℝ) : ℝ) : ℂ) ^ z) ((σ : ℂ) + Complex.I * u) :=
            (differentiableAt_const _).cpow differentiableAt_id
              (Or.inl (by simp [div_pos hx0 hn_pos] : 0 < (((x / (n : ℝ) : ℝ) : ℂ)).re))
          have hlin : Continuous (fun w : ℝ => (σ : ℂ) + Complex.I * (w : ℂ)) :=
            continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
          exact ContinuousAt.comp (g := fun z : ℂ => ((x / (n : ℝ) : ℝ) : ℂ) ^ z)
            (f := fun w : ℝ => (σ : ℂ) + Complex.I * (w : ℂ)) hd.continuousAt hlin.continuousAt
        exact (continuousAt_const.mul hcp).div (by fun_prop) hne
      exact hcont.aestronglyMeasurable
  have hsumm_L : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) := by
    have hL := (LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simp [hσ1])).norm
    refine (hL.mul_right (x ^ (σ + 2))).congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]; ring
  have hlint_lt : ∑' n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume ≤
        ENNReal.ofReal ((if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * Real.pi) := by
      intro n
      have hc_nn : 0 ≤ if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ := by
        split_ifs <;> positivity
      calc ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((if n = 0 then 0 else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹) ∂volume := by
            refine lintegral_mono fun u => ?_
            rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hterm_norm n u)
        _ = ENNReal.ofReal (∫ u : ℝ, (if n = 0 then 0 else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹) := by
            rw [ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
              (Filter.Eventually.of_forall fun u => mul_nonneg hc_nn (by positivity))]
        _ = ENNReal.ofReal ((if n = 0 then 0 else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * Real.pi) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have hsum_le : (∑' n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume) ≤
        ENNReal.ofReal (∑' n : ℕ, (if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * Real.pi) := by
      calc _ ≤ ∑' n : ℕ, ENNReal.ofReal ((if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 2) / (n : ℝ) ^ σ) * Real.pi) :=
            ENNReal.tsum_le_tsum hle
        _ = _ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity) (hsumm_L.mul_right Real.pi)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [integral_congr_ae (Filter.Eventually.of_forall htsum_eq),
    MeasureTheory.integral_tsum hmeas hlint_lt, ← tsum_mul_left]
  have hterm_val : ∀ n : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ, term n u =
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then
          (1 / 2 : ℂ) * (((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ) ^ 2)
        else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [term, hn]
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hk := perron2_kernel (x / (n : ℝ)) σ (div_pos hx0 hn_pos) hσ0
      have hpul : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
            ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2 *
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) =
          ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2 * ((1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))) := by
        have : (fun u : ℝ => ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2 *
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))) =
            fun u : ℝ => (((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) ^ 2) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))) := by
          funext u; ring
        rw [this, integral_const_mul]; ring
      rw [hpul, hk]
      have hmem : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ x / (n : ℝ) := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hx0.le]
        exact ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero hn, h⟩⟩
      by_cases hm : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [if_pos hm, if_pos (hmem.1 hm)]
        push_cast
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
        field_simp [hxC]
      · rw [if_neg hm, if_neg (mt hmem.2 hm), mul_zero]
  rw [tsum_congr hterm_val, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => if_neg hn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => by rw [if_pos hn]

/-- Part 2: Exact pole integral via Fourier inversion + triangle inequality bound `x³ / |t|³ + 4 x² / |t|`. -/
lemma perron2_twisted_pole (x σ t : ℝ) (hx : 1 ≤ x) (hσ1 : 1 < σ) (ht : 1 ≤ |t|) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (1 / (((σ : ℂ) + Complex.I * (u + t)) - 1)) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))‖ ≤
      x ^ 3 / |t| ^ 3 + 4 * x ^ 2 / |t| := by
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  let a : ℂ := (1 : ℂ) - Complex.I * t
  have ha_ge : |t| ≤ ‖a‖ := by
    calc |t| = |-t| := (abs_neg t).symm
      _ = |a.im| := by simp [a]
      _ ≤ ‖a‖ := Complex.abs_im_le_norm _
  have ha1_ge : |t| ≤ ‖a + 1‖ := by
    calc |t| = |-t| := (abs_neg t).symm
      _ = |(a + 1).im| := by simp [a]
      _ ≤ ‖a + 1‖ := Complex.abs_im_le_norm _
  have ha2_ge : |t| ≤ ‖a + 2‖ := by
    calc |t| = |-t| := (abs_neg t).symm
      _ = |(a + 2).im| := by simp [a]
      _ ≤ ‖a + 2‖ := Complex.abs_im_le_norm _
  have ha_ne : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha1_ne : a + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha2_ne : a + 2 ≠ 0 := norm_pos_iff.1 (by linarith)
  -- Explicit continuous L¹ function whose Fourier transform is `1 / ((s - a) * s * (s + 1) * (s + 2))`:
  let cA : ℂ := 1 / (a * (a + 1) * (a + 2))
  let c0 : ℂ := -(1 / (2 * a))
  let c1 : ℂ := 1 / (a + 1)
  let c2 : ℂ := -(1 / (2 * (a + 2)))
  have hcsum : cA + c0 + c1 + c2 = 0 := by
    dsimp only [cA, c0, c1, c2]; field_simp [ha_ne, ha1_ne, ha2_ne]; ring
  let h : ℝ → ℂ := fun w =>
    if 0 ≤ w then
      cA * Complex.exp ((a - σ) * w) + c0 * Complex.exp (-(σ : ℂ) * w) +
        c1 * Complex.exp (-((σ : ℂ) + 1) * w) + c2 * Complex.exp (-((σ : ℂ) + 2) * w)
    else 0
  have hh_cont : Continuous h := by
    refine continuous_if_le continuous_const continuous_id ?_ ?_ ?_
    · fun_prop
    · exact continuous_const.continuousOn
    · intro w hw; rw [← hw]; simp [hcsum]
  have hh_int : Integrable h volume := by
    have hpos : IntegrableOn h (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun w : ℝ => Complex.exp ((a - σ) * (w : ℂ))) (Set.Ioi 0) volume := by
        refine (integrableOn_exp_mul_Ioi (by linarith : (1 - σ) < 0) 0).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp [a])
      have h2 : IntegrableOn (fun w : ℝ => Complex.exp (-(σ : ℂ) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
      have h3 : IntegrableOn (fun w : ℝ => Complex.exp (-((σ : ℂ) + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(σ + 1) < 0) 0).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
      have h4 : IntegrableOn (fun w : ℝ => Complex.exp (-((σ : ℂ) + 2) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(σ + 2) < 0) 0).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
      have hsum : IntegrableOn (fun w : ℝ =>
          cA * Complex.exp ((a - σ) * (w : ℂ)) + c0 * Complex.exp (-(σ : ℂ) * (w : ℂ)) +
            c1 * Complex.exp (-((σ : ℂ) + 1) * (w : ℂ)) + c2 * Complex.exp (-((σ : ℂ) + 2) * (w : ℂ))) (Set.Ioi 0) volume :=
        (((h1.const_mul cA).add (h2.const_mul c0)).add (h3.const_mul c1)).add (h4.const_mul c2)
      refine hsum.congr_fun (fun w hw => ?_) measurableSet_Ioi
      simp only [h, if_pos (Set.mem_Ioi.1 hw).le]
    have hneg : IntegrableOn h (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun w hw => ?_) measurableSet_Iic
      by_cases h0 : w = 0
      · simp [h, h0, hcsum]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push_neg; exact lt_of_le_of_ne this h0
        simp [h, hlt]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hFT : ∀ ξ : ℝ,
      (𝓕 h) ξ = 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew0 : (fun w : ℝ => Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I) • h w) =
        fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w := by
      funext w; rw [smul_eq_mul]; congr 2; push_cast; ring
    rw [hrew0]
    have hzero : ∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      by_cases h0 : w = 0
      · simp [h, h0, hcsum]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push_neg; exact lt_of_le_of_ne this h0
        simp [h, hlt]
    have hsplit : ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w =
        (∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) +
        (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) := by
      have hint_e : Integrable (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) volume := by
        refine hh_int.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
        rw [norm_mul, show -2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ) = ↑(-2 * Real.pi * w * ξ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_e.integrableOn hint_e.integrableOn]
    rw [hsplit, hzero, zero_add]
    let s : ℂ := (σ : ℂ) + Complex.I * (2 * Real.pi * ξ)
    have hsa_re : 0 < (s - a).re := by simp [s, a]; linarith
    have hs_re : 0 < s.re := by simp [s, hσ0]
    have hs1_re : 0 < (s + 1).re := by simp [s]; linarith
    have hs2_re : 0 < (s + 2).re := by simp [s]; linarith
    have hrew : Set.EqOn (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w)
        (fun w : ℝ => cA * Complex.exp (-(s - a) * w) + c0 * Complex.exp (-s * w) +
          c1 * Complex.exp (-(s + 1) * w) + c2 * Complex.exp (-(s + 2) * w)) (Set.Ioi 0) := by
      intro w hw
      simp only [h, if_pos (Set.mem_Ioi.1 hw).le, mul_add]
      have e1 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * (cA * Complex.exp ((a - σ) * w)) =
          cA * Complex.exp (-(s - a) * w) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [s]; push_cast; ring
      have e2 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * (c0 * Complex.exp (-(σ : ℂ) * w)) =
          c0 * Complex.exp (-s * w) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [s]; push_cast; ring
      have e3 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * (c1 * Complex.exp (-((σ : ℂ) + 1) * w)) =
          c1 * Complex.exp (-(s + 1) * w) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [s]; push_cast; ring
      have e4 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * (c2 * Complex.exp (-((σ : ℂ) + 2) * w)) =
          c2 * Complex.exp (-(s + 2) * w) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [s]; push_cast; ring
      rw [e1, e2, e3, e4]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have iA : IntegrableOn (fun w : ℝ => cA * Complex.exp (-(s - a) * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hsa_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)).const_mul cA
    have i0 : IntegrableOn (fun w : ℝ => c0 * Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)).const_mul c0
    have i1 : IntegrableOn (fun w : ℝ => c1 * Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs1_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)).const_mul c1
    have i2 : IntegrableOn (fun w : ℝ => c2 * Complex.exp (-(s + 2) * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs2_re) 0).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)).const_mul c2
    have iA0 : IntegrableOn (fun w : ℝ => cA * Complex.exp (-(s - a) * (w : ℂ)) + c0 * Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      iA.add i0
    have iA01 : IntegrableOn (fun w : ℝ => cA * Complex.exp (-(s - a) * (w : ℂ)) + c0 * Complex.exp (-s * (w : ℂ)) + c1 * Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      iA0.add i1
    rw [integral_add iA01 i2, integral_add iA0 i1, integral_add iA i0,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul hsa_re, integral_Ioi_exp_neg_mul hs_re,
      integral_Ioi_exp_neg_mul hs1_re, integral_Ioi_exp_neg_mul hs2_re]
    have hsa_ne : s - a ≠ 0 := fun h => by simp [h] at hsa_re
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by simp [h] at hs1_re
    have hs2 : s + 2 ≠ 0 := fun h => by simp [h] at hs2_re
    change cA * (1 / (s - a)) + c0 * (1 / s) + c1 * (1 / (s + 1)) + c2 * (1 / (s + 2)) =
      1 / ((s - a) * s * (s + 1) * (s + 2))
    dsimp only [cA, c0, c1, c2]; field_simp [ha_ne, ha1_ne, ha2_ne, hsa_ne, hs0, hs1, hs2]; ring
  have hFT_int : Integrable (𝓕 h) volume := by
    have hcont : Continuous (𝓕 h) := by
      have : (𝓕 h) = fun ξ : ℝ => 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2)) := funext hFT
      rw [this]
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      have hne : ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2) ≠ 0 := by
        have ha' : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp [a] at this; linarith
        have h0 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h2 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' h0) h1) h2
      exact continuousAt_const.div (by fun_prop) hne
    let C : ℝ := 1 / ((σ - 1) * σ * min 1 ((2 * Real.pi) ^ 2))
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hFT ξ, norm_div, norm_one, norm_mul, norm_mul, norm_mul]
    have ha' : σ - 1 ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ := by
      calc σ - 1 ≤ |((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a).re| := by simp [a, le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    have h0 : σ ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ := by
      calc σ ≤ |((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    have h12 : 1 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
      have h1sq : 1 + (2 * Real.pi * ξ) ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have hle : ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ ≤
          ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)]
    have hmin_pos : 0 < min 1 ((2 * Real.pi) ^ 2) := lt_min one_pos (by positivity)
    have hlow : min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : min 1 ((2 * Real.pi) ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ]
    have hden_ge : (σ - 1) * σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ := by
      have h1 : (σ - 1) * σ ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ :=
        mul_le_mul ha' h0 hσ0.le (norm_nonneg _)
      have h2 : min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤
          ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖ :=
        hlow.trans h12
      calc (σ - 1) * σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)
          = ((σ - 1) * σ) * (min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) := by ring
        _ ≤ (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖) *
            (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    calc 1 / (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 2‖)
        ≤ 1 / ((σ - 1) * σ * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = C * (1 + ξ ^ 2)⁻¹ := by dsimp [C]; field_simp
  -- Apply Fourier inversion at `Real.log x`, change variable `u = 2 π ξ`, multiply by `x^(σ + 2)`:
  have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hFT_int) (Real.log x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hchg : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp (Complex.I * u * Real.log x) /
        (((σ : ℂ) + Complex.I * u - a) * ((σ : ℂ) + Complex.I * u) *
         ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) = h (Real.log x) := by
    have hmul := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * u * Real.log x) /
        (((σ : ℂ) + Complex.I * u - a) * ((σ : ℂ) + Complex.I * u) *
         ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)))
      (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hmul
    have hrew : (fun ξ : ℝ => Complex.exp (Complex.I * ↑(2 * Real.pi * ξ) * Real.log x) /
          (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) - a) * ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) *
           ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 1) * ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 2))) =
        fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * ξ * -Real.log x) * Complex.I) • (𝓕 h) ξ := by
      funext ξ; rw [smul_eq_mul, hFT ξ, div_eq_mul_inv, one_div]; push_cast; congr 1; congr 1; ring
    rw [hrew, hinv] at hmul
    rw [hmul]; simp [Complex.real_smul, one_div]
  have heq : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (1 / (((σ : ℂ) + Complex.I * (u + t)) - 1)) * (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)) =
      (x : ℂ) ^ ((σ : ℂ) + 2) * h (Real.log x) := by
    rw [← hchg, mul_left_comm ((x : ℂ) ^ ((σ : ℂ) + 2))]
    congr 1; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hpow : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) =
        (x : ℂ) ^ ((σ : ℂ) + 2) * Complex.exp (Complex.I * u * Real.log x) := by
      rw [show ((σ : ℂ) + Complex.I * u + 2) = ((σ : ℂ) + 2) + Complex.I * u by ring,
        Complex.cpow_add _ _ hxC]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx0.le]
      congr 1; ring
    have ha_eq : ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) - 1 = (σ : ℂ) + Complex.I * u - a := by
      dsimp [a]; ring
    dsimp only; rw [hpow, ha_eq]; simp only [one_div, div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  simp only [h, if_pos (Real.log_nonneg hx)]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
  have h1 : ‖(x : ℂ) ^ ((σ : ℂ) + 2) * (cA * Complex.exp ((a - σ) * Real.log x))‖ ≤ x ^ 3 / |t| ^ 3 := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 2).re = σ + 2 by simp,
      Complex.norm_exp, show ((a - σ) * (Real.log x : ℂ)).re = (1 - σ) * Real.log x by simp [a]]
    have hprod : x ^ (σ + 2) * Real.exp ((1 - σ) * Real.log x) = x ^ 3 := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 2) + (1 - σ) * Real.log x =
        Real.log x * ((3 : ℕ) : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos hx0, Real.rpow_natCast]
    have hcA : ‖cA‖ ≤ 1 / |t| ^ 3 := by
      dsimp only [cA]; rw [norm_div, norm_one, norm_mul, norm_mul]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc |t| ^ 3 = |t| * |t| * |t| := by ring
        _ ≤ ‖a‖ * ‖a + 1‖ * ‖a + 2‖ := by gcongr
    calc x ^ (σ + 2) * (‖cA‖ * Real.exp ((1 - σ) * Real.log x))
        = (x ^ (σ + 2) * Real.exp ((1 - σ) * Real.log x)) * ‖cA‖ := by ring
      _ = x ^ 3 * ‖cA‖ := by rw [hprod]
      _ ≤ x ^ 3 * (1 / |t| ^ 3) := mul_le_mul_of_nonneg_left hcA (by positivity)
      _ = x ^ 3 / |t| ^ 3 := by ring
  have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + 2) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x))‖ ≤ x ^ 2 / |t| := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 2).re = σ + 2 by simp,
      Complex.norm_exp, show (-(σ : ℂ) * (Real.log x : ℂ)).re = -σ * Real.log x by simp]
    have hprod : x ^ (σ + 2) * Real.exp (-σ * Real.log x) = x ^ 2 := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 2) + -σ * Real.log x =
        Real.log x * ((2 : ℕ) : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos hx0, Real.rpow_natCast]
    have hc0 : ‖c0‖ ≤ 1 / |t| := by
      dsimp only [c0]; rw [norm_neg, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc x ^ (σ + 2) * (‖c0‖ * Real.exp (-σ * Real.log x))
        = (x ^ (σ + 2) * Real.exp (-σ * Real.log x)) * ‖c0‖ := by ring
      _ = x ^ 2 * ‖c0‖ := by rw [hprod]
      _ ≤ x ^ 2 * (1 / |t|) := mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ = x ^ 2 / |t| := by ring
  have h3 : ‖(x : ℂ) ^ ((σ : ℂ) + 2) * (c1 * Complex.exp (-((σ : ℂ) + 1) * Real.log x))‖ ≤ x ^ 2 / |t| := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 2).re = σ + 2 by simp,
      Complex.norm_exp, show (-((σ : ℂ) + 1) * (Real.log x : ℂ)).re = -(σ + 1) * Real.log x by simp]
    have hprod : x ^ (σ + 2) * Real.exp (-(σ + 1) * Real.log x) = x := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 2) + -(σ + 1) * Real.log x = Real.log x by ring,
        Real.exp_log hx0]
    have hc1 : ‖c1‖ ≤ 1 / |t| := by
      dsimp only [c1]; rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by linarith) ha1_ge
    calc x ^ (σ + 2) * (‖c1‖ * Real.exp (-(σ + 1) * Real.log x))
        = (x ^ (σ + 2) * Real.exp (-(σ + 1) * Real.log x)) * ‖c1‖ := by ring
      _ = x * ‖c1‖ := by rw [hprod]
      _ ≤ x ^ 2 * (1 / |t|) := mul_le_mul (by nlinarith) hc1 (norm_nonneg _) (by positivity)
      _ = x ^ 2 / |t| := by ring
  have h4 : ‖(x : ℂ) ^ ((σ : ℂ) + 2) * (c2 * Complex.exp (-((σ : ℂ) + 2) * Real.log x))‖ ≤ x ^ 2 / |t| := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 2).re = σ + 2 by simp,
      Complex.norm_exp, show (-((σ : ℂ) + 2) * (Real.log x : ℂ)).re = -(σ + 2) * Real.log x by simp]
    have hprod : x ^ (σ + 2) * Real.exp (-(σ + 2) * Real.log x) = 1 := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 2) + -(σ + 2) * Real.log x = 0 by ring,
        Real.exp_zero]
    have hc2 : ‖c2‖ ≤ 1 / |t| := by
      dsimp only [c2]; rw [norm_neg, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc x ^ (σ + 2) * (‖c2‖ * Real.exp (-(σ + 2) * Real.log x))
        = (x ^ (σ + 2) * Real.exp (-(σ + 2) * Real.log x)) * ‖c2‖ := by ring
      _ = 1 * ‖c2‖ := by rw [hprod]
      _ ≤ x ^ 2 * (1 / |t|) := mul_le_mul (by nlinarith) hc2 (norm_nonneg _) (by positivity)
      _ = x ^ 2 / |t| := by ring
  rw [mul_add, mul_add, mul_add]
  have t1 := norm_add_le
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (cA * Complex.exp ((a - σ) * Real.log x)) +
     (x : ℂ) ^ ((σ : ℂ) + 2) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x)) +
     (x : ℂ) ^ ((σ : ℂ) + 2) * (c1 * Complex.exp (-((σ : ℂ) + 1) * Real.log x)))
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (c2 * Complex.exp (-((σ : ℂ) + 2) * Real.log x)))
  have t2 := norm_add_le
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (cA * Complex.exp ((a - σ) * Real.log x)) +
     (x : ℂ) ^ ((σ : ℂ) + 2) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x)))
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (c1 * Complex.exp (-((σ : ℂ) + 1) * Real.log x)))
  have t3 := norm_add_le
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (cA * Complex.exp ((a - σ) * Real.log x)))
    ((x : ℂ) ^ ((σ : ℂ) + 2) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x)))
  have hx2_nn : 0 ≤ x ^ 2 / |t| := by positivity
  have h4x : 4 * x ^ 2 / |t| = 4 * (x ^ 2 / |t|) := by ring
  linarith

end TwistedPerron2

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 :=
  ⟨fun x σ t hx hσ1 _ => TwistedPerron2.perron2_twisted_psi2 x σ t hx hσ1,
   fun x σ t hx hσ1 _ ht => TwistedPerron2.perron2_twisted_pole x σ t hx hσ1 ht⟩
