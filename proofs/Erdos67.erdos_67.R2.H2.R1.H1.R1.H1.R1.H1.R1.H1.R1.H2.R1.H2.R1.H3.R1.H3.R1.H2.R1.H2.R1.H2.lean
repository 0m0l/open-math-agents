import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Twisted Once-Smoothed Perron Identity and Pole Bound

Proves `H2` of `...H3.R1.H2.R1.H2.R1` via Fourier inversion
(`Continuous.fourierInv_fourier_eq`) and `MeasureTheory.integral_tsum` with
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
-/

open scoped BigOperators FourierTransform
open ArithmeticFunction Complex MeasureTheory Filter

namespace TwistedPerron1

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
      funext x; rw [norm_mul, Complex.norm_exp]; congr 2; simp
    rw [hnorm]
    have hexp : Tendsto (fun x : ℝ => Real.exp (-z.re * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hz) tendsto_id)
    simpa using hexp.const_mul ‖-(1 / z)‖
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hz) 0
    refine h1.mono' (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun u => by rw [Complex.norm_exp]; simp)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Once-smoothed Perron kernel via Fourier inversion. -/
private lemma perron1_kernel (y σ : ℝ) (hy : 0 < y) (hσ : 0 < σ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (y : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) =
    if 1 ≤ y then (((1 - y⁻¹) : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun w =>
    if 0 ≤ w then (((1 - Real.exp (-w)) * Real.exp (-σ * w) : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    refine continuous_if_le continuous_const continuous_id ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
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
      have he0 : 0 < Real.exp (-w) := Real.exp_pos _
      have he1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
      nlinarith [Real.exp_pos (-σ * w)]
    have hneg : IntegrableOn f (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun w hw => ?_) measurableSet_Iic
      by_cases h0 : w = 0
      · simp [f, h0]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push Not; exact lt_of_le_of_ne this h0
        simp [f, hlt]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hFT : ∀ ξ : ℝ,
      (𝓕 f) ξ = 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) := by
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
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push Not; exact lt_of_le_of_ne this h0
        simp [f, hlt]
    have hsplit : ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w =
        (∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) +
        (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) := by
      have hcont_e : Continuous (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hf_cont
      have hint_e : Integrable (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w) volume := by
        refine hf_int.norm.mono' hcont_e.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
        rw [norm_mul, show -2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ) = ↑(-2 * Real.pi * w * ξ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_e.integrableOn hint_e.integrableOn]
    rw [hsplit, hzero, zero_add]
    let s : ℂ := (σ : ℂ) + Complex.I * (2 * Real.pi * ξ)
    have hs_re : 0 < s.re := by simp [s, hσ]
    have hs1_re : 0 < (s + 1).re := by simp [s]; linarith
    have hrew : Set.EqOn (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * f w)
        (fun w : ℝ => Complex.exp (-s * w) - Complex.exp (-(s + 1) * w)) (Set.Ioi 0) := by
      intro w hw
      simp only [f, if_pos (Set.mem_Ioi.1 hw).le]
      push_cast
      have h1 : Complex.exp (-2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ)) * Complex.exp (-(σ : ℂ) * (w : ℂ)) =
          Complex.exp (-s * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [s]; push_cast; ring
      have h2 : Complex.exp (-s * (w : ℂ)) * Complex.exp (-(w : ℂ)) = Complex.exp (-(s + 1) * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-2 * Real.pi * Complex.I * ↑w * ↑ξ) * ((1 - Complex.exp (-↑w)) * Complex.exp (-↑σ * ↑w))
          = (Complex.exp (-2 * Real.pi * Complex.I * ↑w * ↑ξ) * Complex.exp (-(↑σ) * ↑w)) * (1 - Complex.exp (-↑w)) := by ring
        _ = Complex.exp (-s * ↑w) - Complex.exp (-s * ↑w) * Complex.exp (-↑w) := by rw [h1]; ring
        _ = _ := by rw [h2]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint0 : IntegrableOn (fun w : ℝ => Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs_re) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
    have hint1 : IntegrableOn (fun w : ℝ => Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs1_re) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
    rw [integral_sub hint0 hint1, integral_Ioi_exp_neg_mul hs_re, integral_Ioi_exp_neg_mul hs1_re]
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by simp [h] at hs1_re
    change 1 / s - 1 / (s + 1) = 1 / (s * (s + 1))
    field_simp [hs0, hs1]; ring
  have hFT_int : Integrable (𝓕 f) volume := by
    have hcont : Continuous (𝓕 f) := by
      have : (𝓕 f) = fun ξ : ℝ => 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) := funext hFT
      rw [this]
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      have hne : ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) ≠ 0 := by
        have h0 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero h0 h1
      have hlin : Continuous (fun w : ℝ => (σ : ℂ) + Complex.I * (2 * Real.pi * (w : ℂ))) :=
        continuous_const.add (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      exact continuousAt_const.div (hlin.mul (hlin.add continuous_const)).continuousAt hne
    let C : ℝ := 1 / min (σ * (σ + 1)) ((2 * Real.pi) ^ 2)
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hFT ξ, norm_div, norm_one, norm_mul]
    have h0sq : σ ^ 2 + (2 * Real.pi * ξ) ^ 2 = ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h1sq : (σ + 1) ^ 2 + (2 * Real.pi * ξ) ^ 2 = ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hden_sq : (σ * (σ + 1) + (2 * Real.pi * ξ) ^ 2) ^ 2 ≤
        (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖) ^ 2 := by
      have hrhs : (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖) ^ 2 =
          (σ ^ 2 + (2 * Real.pi * ξ) ^ 2) * ((σ + 1) ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
        rw [mul_pow, ← h0sq, ← h1sq]
      rw [hrhs]; nlinarith [sq_nonneg (2 * Real.pi * ξ)]
    have hden1 : σ * (σ + 1) + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ :=
      le_of_sq_le_sq hden_sq (by positivity)
    have hmin_pos : 0 < min (σ * (σ + 1)) ((2 * Real.pi) ^ 2) := lt_min (by positivity) (by positivity)
    have hlow : min (σ * (σ + 1)) ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤ σ * (σ + 1) + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : min (σ * (σ + 1)) ((2 * Real.pi) ^ 2) ≤ σ * (σ + 1) := min_le_left _ _
      have h2 : min (σ * (σ + 1)) ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ]
    calc 1 / (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖)
        ≤ 1 / (min (σ * (σ + 1)) ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) (hlow.trans hden1)
      _ = C * (1 + ξ ^ 2)⁻¹ := by dsimp [C]; field_simp
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFT_int) (Real.log y)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hinv' : ∫ ξ : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * Real.log y * ξ) /
        (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
         ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) = f (Real.log y) := by
    convert hinv using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [smul_eq_mul, hFT ξ, div_eq_mul_inv, one_div]; congr 2; push_cast; ring
  have hchg : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp (Complex.I * u * Real.log y) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) = f (Real.log y) := by
    have hmul := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * u * Real.log y) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hmul
    have hrew : (fun ξ : ℝ => Complex.exp (Complex.I * ↑(2 * Real.pi * ξ) * Real.log y) /
          (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) * ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 1))) =
        fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * Real.log y * ξ) /
          (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) * ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) := by
      funext ξ; push_cast; congr 1; congr 1; ring
    rw [hrew, hinv'] at hmul
    rw [hmul]; simp [Complex.real_smul, one_div]
  have hy_mul : (y : ℂ) ^ (σ : ℂ) * f (Real.log y) = if 1 ≤ y then (((1 - y⁻¹) : ℝ) : ℂ) else 0 := by
    by_cases hy1 : 1 ≤ y
    · simp only [f, if_pos (Real.log_nonneg hy1), if_pos hy1]
      rw [← Complex.ofReal_cpow hy.le, ← Complex.ofReal_mul]
      congr 1
      rw [Real.exp_neg, Real.exp_log hy, Real.rpow_def_of_pos hy]
      have : Real.exp (Real.log y * σ) * Real.exp (-σ * Real.log y) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      calc Real.exp (Real.log y * σ) * ((1 - y⁻¹) * Real.exp (-σ * Real.log y))
          = (1 - y⁻¹) * (Real.exp (Real.log y * σ) * Real.exp (-σ * Real.log y)) := by ring
        _ = 1 - y⁻¹ := by rw [this, mul_one]
    · have hly0 : ¬(0 ≤ Real.log y) := by push Not; exact Real.log_neg hy (by linarith)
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

/-- Part 1: Twisted once-smoothed Perron identity for `ψ₁(x; t)`. -/
lemma perron1_twisted_psi1 (x σ t : ℝ) (hx : 1 ≤ x) (hσ1 : 1 < σ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (-deriv riemannZeta ((σ : ℂ) + Complex.I * (u + t)) /
          riemannZeta ((σ : ℂ) + Complex.I * (u + t))) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) := by
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 < σ := by linarith
  let term : ℕ → ℝ → ℂ := fun n u =>
    if n = 0 then 0 else
      ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) *
        ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))
  have htsum_eq : ∀ u : ℝ,
      (-deriv riemannZeta ((σ : ℂ) + Complex.I * (u + t)) /
        riemannZeta ((σ : ℂ) + Complex.I * (u + t))) *
        (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) /
          (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) =
      ∑' n : ℕ, term n u := by
    intro u
    have hre : 1 < ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))).re := by simp [hσ1]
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
      have hnpow : (n : ℂ) ^ ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) =
          (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) * (n : ℂ) ^ (Complex.I * t) := by
        rw [← Complex.cpow_add _ _ hnC]; congr 1; ring
      have hnin : ((n : ℂ) ^ (Complex.I * t))⁻¹ = (n : ℂ) ^ (-Complex.I * t) := by
        rw [← Complex.cpow_neg]; congr 1; ring
      have hcp : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) =
          (x : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
        have hx1 : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) = (x : ℂ) * (x : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
          rw [add_comm ((σ : ℂ) + Complex.I * u) 1, Complex.cpow_add _ _ hxC, Complex.cpow_one]
        have hdiv : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u) =
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) := by
          rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hnC,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hx0 hn_pos).ne'),
            ← Complex.exp_sub, ← Complex.ofReal_log hx0.le, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log (div_pos hx0 hn_pos).le,
            Real.log_div hx0.ne' hn_pos.ne']
          congr 1; push_cast; ring
        rw [hx1, mul_div_assoc, hdiv]
      rw [hnpow, div_eq_mul_inv ((Λ n : ℝ) : ℂ), mul_inv, hnin]
      calc ((Λ n : ℝ) : ℂ) * (((n : ℂ) ^ ((σ : ℂ) + Complex.I * u))⁻¹ * (n : ℂ) ^ (-Complex.I * t)) *
            (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))
          = ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
            ((x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) / (n : ℂ) ^ ((σ : ℂ) + Complex.I * u)) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) := by rw [div_eq_mul_inv ((x : ℂ) ^ _)]; ring
        _ = _ := by rw [hcp]; ring
  have hterm_norm : ∀ n : ℕ, ∀ u : ℝ,
      ‖term n u‖ ≤ (if n = 0 then 0 else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹ := by
    intro n u
    by_cases hn : n = 0
    · simp [term, hn]
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), show (-Complex.I * (t : ℂ)).re = 0 by simp,
        Real.rpow_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx0 hn_pos),
        show ((σ : ℂ) + Complex.I * u).re = σ by simp,
        Real.div_rpow hx0.le hn_pos.le, norm_mul]
      have hden : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ := by
        have h0sq : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
        have hle : ‖(σ : ℂ) + Complex.I * u‖ ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
            Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
        nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * u)]
      have hx_pow : x * x ^ σ = x ^ (σ + 1) := by
        rw [Real.rpow_add hx0, Real.rpow_one]; ring
      calc Λ n * x * (x ^ σ / (n : ℝ) ^ σ) / (‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖)
          ≤ Λ n * x * (x ^ σ / (n : ℝ) ^ σ) / (1 + u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹ := by rw [← hx_pow]; ring
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (term n) volume := by
    intro n
    by_cases hn : n = 0
    · simp only [term, if_pos hn]; exact aestronglyMeasurable_const
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hcont : Continuous (fun u : ℝ =>
          ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) *
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        have hne : ((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) ≠ 0 := by
          have h0 : (σ : ℂ) + Complex.I * u ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have h1 : (σ : ℂ) + Complex.I * u + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          exact mul_ne_zero h0 h1
        have hlin : Continuous (fun w : ℝ => (σ : ℂ) + Complex.I * (w : ℂ)) :=
          continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
        have hcp : ContinuousAt (fun w : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * w)) u := by
          have hd : DifferentiableAt ℂ (fun z : ℂ => ((x / (n : ℝ) : ℝ) : ℂ) ^ z) ((σ : ℂ) + Complex.I * u) :=
            (differentiableAt_const _).cpow differentiableAt_id
              (Or.inl (by simp [div_pos hx0 hn_pos] : 0 < (((x / (n : ℝ) : ℝ) : ℂ)).re))
          exact ContinuousAt.comp (g := fun z : ℂ => ((x / (n : ℝ) : ℝ) : ℂ) ^ z)
            (f := fun w : ℝ => (σ : ℂ) + Complex.I * (w : ℂ)) hd.continuousAt hlin.continuousAt
        exact (continuousAt_const.mul hcp).div (hlin.mul (hlin.add continuous_const)).continuousAt hne
      exact hcont.aestronglyMeasurable
  have hsumm_L : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) := by
    have hL := (LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simp [hσ1])).norm
    refine (hL.mul_right (x ^ (σ + 1))).congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]; ring
  have hlint_lt : ∑' n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume ≤
        ENNReal.ofReal ((if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * Real.pi) := by
      intro n
      have hc_nn : 0 ≤ if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ := by
        split_ifs <;> positivity
      calc ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((if n = 0 then 0 else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹) ∂volume := by
            refine lintegral_mono fun u => ?_
            rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hterm_norm n u)
        _ = ENNReal.ofReal (∫ u : ℝ, (if n = 0 then 0 else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + u ^ 2)⁻¹) := by
            rw [ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
              (Filter.Eventually.of_forall fun u => mul_nonneg hc_nn (by positivity))]
        _ = ENNReal.ofReal ((if n = 0 then 0 else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * Real.pi) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have hsum_le : (∑' n : ℕ, ∫⁻ u : ℝ, ‖term n u‖ₑ ∂volume) ≤
        ENNReal.ofReal (∑' n : ℕ, (if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * Real.pi) := by
      calc _ ≤ ∑' n : ℕ, ENNReal.ofReal ((if n = 0 then (0 : ℝ) else Λ n * x ^ (σ + 1) / (n : ℝ) ^ σ) * Real.pi) :=
            ENNReal.tsum_le_tsum hle
        _ = _ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity) (hsumm_L.mul_right Real.pi)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [integral_congr_ae (Filter.Eventually.of_forall htsum_eq),
    MeasureTheory.integral_tsum hmeas hlint_lt, ← tsum_mul_left]
  have hterm_val : ∀ n : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ, term n u =
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then
          ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ)
        else 0 := by
    intro n
    by_cases hn : n = 0
    · simp [term, hn]
    · simp only [term, if_neg hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hk := perron1_kernel (x / (n : ℝ)) σ (div_pos hx0 hn_pos) hσ0
      have hpul : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
            ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) *
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) =
          ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))) := by
        have : (fun u : ℝ => ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ) *
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))) =
            fun u : ℝ => (((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * (x : ℂ)) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + Complex.I * u) /
              (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))) := by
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
  rw [tsum_congr hterm_val, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => if_neg hn)]
  refine Finset.sum_congr rfl fun n hn => by rw [if_pos hn]

/-- Part 2: Exact pole integral via Fourier inversion + triangle inequality bound `x² / |t|² + 4 x / |t|`. -/
lemma perron1_twisted_pole (x σ t : ℝ) (hx : 1 ≤ x) (hσ1 : 1 < σ) (ht : 1 ≤ |t|) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (1 / (((σ : ℂ) + Complex.I * (u + t)) - 1)) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1))‖ ≤
      x ^ 2 / |t| ^ 2 + 4 * x / |t| := by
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
  have ha_ne : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha1_ne : a + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let cA : ℂ := 1 / (a * (a + 1))
  let c0 : ℂ := -(1 / a)
  let c1 : ℂ := 1 / (a + 1)
  have hcsum : cA + c0 + c1 = 0 := by
    dsimp only [cA, c0, c1]; field_simp [ha_ne, ha1_ne]; ring
  let h : ℝ → ℂ := fun w =>
    if 0 ≤ w then
      cA * Complex.exp ((a - σ) * w) + c0 * Complex.exp (-(σ : ℂ) * w) +
        c1 * Complex.exp (-((σ : ℂ) + 1) * w)
    else 0
  have hh_cont : Continuous h := by
    refine continuous_if_le continuous_const continuous_id ?_ ?_ ?_
    · exact (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).add
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).add
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).continuousOn
    · exact continuous_const.continuousOn
    · intro w hw; rw [← hw]; simp [hcsum]
  have hh_int : Integrable h volume := by
    have hpos : IntegrableOn h (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun w : ℝ => Complex.exp ((a - σ) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : (1 - σ) < 0) 0).mono'
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp [a])
      have h2 : IntegrableOn (fun w : ℝ => Complex.exp (-(σ : ℂ) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).mono'
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
      have h3 : IntegrableOn (fun w : ℝ => Complex.exp (-((σ : ℂ) + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(σ + 1) < 0) 0).mono'
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
          (Filter.Eventually.of_forall fun w => by rw [Complex.norm_exp]; simp)
      have hsum : IntegrableOn (fun w : ℝ =>
          cA * Complex.exp ((a - σ) * (w : ℂ)) + c0 * Complex.exp (-(σ : ℂ) * (w : ℂ)) +
            c1 * Complex.exp (-((σ : ℂ) + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
        ((h1.const_mul cA).add (h2.const_mul c0)).add (h3.const_mul c1)
      refine hsum.congr_fun (fun w hw => ?_) measurableSet_Ioi
      simp only [h, if_pos (Set.mem_Ioi.1 hw).le]
    have hneg : IntegrableOn h (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr_fun (fun w hw => ?_) measurableSet_Iic
      by_cases h0 : w = 0
      · simp [h, h0, hcsum]
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push Not; exact lt_of_le_of_ne this h0
        simp [h, hlt]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hFT : ∀ ξ : ℝ,
      (𝓕 h) ξ = 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
        ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) := by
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
      · have hlt : ¬(0 ≤ w) := by have := Set.mem_Iic.1 hw; push Not; exact lt_of_le_of_ne this h0
        simp [h, hlt]
    have hsplit : ∫ w : ℝ, Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w =
        (∫ w in Set.Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) +
        (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) := by
      have hcont_e : Continuous (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hh_cont
      have hint_e : Integrable (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w) volume := by
        refine hh_int.norm.mono' hcont_e.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
        rw [norm_mul, show -2 * Real.pi * Complex.I * (w : ℂ) * (ξ : ℂ) = ↑(-2 * Real.pi * w * ξ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_e.integrableOn hint_e.integrableOn]
    rw [hsplit, hzero, zero_add]
    let s : ℂ := (σ : ℂ) + Complex.I * (2 * Real.pi * ξ)
    have hsa_re : 0 < (s - a).re := by simp [s, a]; linarith
    have hs_re : 0 < s.re := by simp [s, hσ0]
    have hs1_re : 0 < (s + 1).re := by simp [s]; linarith
    have hrew : Set.EqOn (fun w : ℝ => Complex.exp (-2 * Real.pi * Complex.I * w * ξ) * h w)
        (fun w : ℝ => cA * Complex.exp (-(s - a) * w) + c0 * Complex.exp (-s * w) +
          c1 * Complex.exp (-(s + 1) * w)) (Set.Ioi 0) := by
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
      rw [e1, e2, e3]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have iA : IntegrableOn (fun w : ℝ => cA * Complex.exp (-(s - a) * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hsa_re) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun w => by dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.norm_exp]; simp)).const_mul cA
    have i0 : IntegrableOn (fun w : ℝ => c0 * Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs_re) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun w => by dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.norm_exp]; simp)).const_mul c0
    have i1 : IntegrableOn (fun w : ℝ => c1 * Complex.exp (-(s + 1) * (w : ℂ))) (Set.Ioi 0) volume :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hs1_re) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun w => by dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.norm_exp]; simp)).const_mul c1
    have iA0 : IntegrableOn (fun w : ℝ => cA * Complex.exp (-(s - a) * (w : ℂ)) + c0 * Complex.exp (-s * (w : ℂ))) (Set.Ioi 0) volume :=
      iA.add i0
    rw [integral_add iA0 i1, integral_add iA i0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_exp_neg_mul hsa_re, integral_Ioi_exp_neg_mul hs_re, integral_Ioi_exp_neg_mul hs1_re]
    have hsa_ne : s - a ≠ 0 := fun h => by simp [h] at hsa_re
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs_re
    have hs1 : s + 1 ≠ 0 := fun h => by simp [h] at hs1_re
    change cA * (1 / (s - a)) + c0 * (1 / s) + c1 * (1 / (s + 1)) = 1 / ((s - a) * s * (s + 1))
    dsimp only [cA, c0, c1]
    field_simp [ha_ne, ha1_ne, hsa_ne, hs0, hs1]; ring
  have hFT_int : Integrable (𝓕 h) volume := by
    have hcont : Continuous (𝓕 h) := by
      have : (𝓕 h) = fun ξ : ℝ => 1 / (((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1)) := funext hFT
      rw [this]
      refine continuous_iff_continuousAt.2 fun ξ => ?_
      have hne : ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ)) *
          ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1) ≠ 0 := by
        have ha' : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp [a] at this; linarith
        have h0 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero (mul_ne_zero ha' h0) h1
      have hlin : Continuous (fun w : ℝ => (σ : ℂ) + Complex.I * (2 * Real.pi * (w : ℂ))) :=
        continuous_const.add (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      exact continuousAt_const.div (((hlin.sub continuous_const).mul hlin).mul (hlin.add continuous_const)).continuousAt hne
    let C : ℝ := 1 / ((σ - 1) * min 1 ((2 * Real.pi) ^ 2))
    refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hFT ξ, norm_div, norm_one, norm_mul, norm_mul]
    have ha' : σ - 1 ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ := by
      calc σ - 1 ≤ |((σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a).re| := by simp [a, le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    have h01 : 1 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ := by
      have h0sq : 1 + (2 * Real.pi * ξ) ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have hle : ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ ≤
          ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * (2 * Real.pi * ξ))]
    have hmin_pos : 0 < min 1 ((2 * Real.pi) ^ 2) := lt_min one_pos (by positivity)
    have hlow : min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : min 1 ((2 * Real.pi) ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 ((2 * Real.pi) ^ 2) ≤ (2 * Real.pi) ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ]
    have hden_ge : (σ - 1) * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2) ≤
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
        ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖ := by
      calc (σ - 1) * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)
          = (σ - 1) * (min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) := by ring
        _ ≤ ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ *
            (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ * ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖) :=
            mul_le_mul ha' (hlow.trans h01) (by positivity) (norm_nonneg _)
        _ = _ := by ring
    calc 1 / (‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) - a‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ)‖ *
            ‖(σ : ℂ) + Complex.I * (2 * Real.pi * ξ) + 1‖)
        ≤ 1 / ((σ - 1) * min 1 ((2 * Real.pi) ^ 2) * (1 + ξ ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = C * (1 + ξ ^ 2)⁻¹ := by dsimp [C]; field_simp
  have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hFT_int) (Real.log x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hchg : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      Complex.exp (Complex.I * u * Real.log x) /
        (((σ : ℂ) + Complex.I * u - a) * ((σ : ℂ) + Complex.I * u) *
         ((σ : ℂ) + Complex.I * u + 1)) = h (Real.log x) := by
    have hmul := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * u * Real.log x) /
        (((σ : ℂ) + Complex.I * u - a) * ((σ : ℂ) + Complex.I * u) *
         ((σ : ℂ) + Complex.I * u + 1))) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hmul
    have hrew : (fun ξ : ℝ => Complex.exp (Complex.I * ↑(2 * Real.pi * ξ) * Real.log x) /
          (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) - a) * ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) *
           ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) + 1))) =
        fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * ξ * -Real.log x) * Complex.I) • (𝓕 h) ξ := by
      funext ξ; rw [smul_eq_mul, hFT ξ, div_eq_mul_inv, one_div]; push_cast; congr 1; congr 1; ring
    rw [hrew, hinv] at hmul
    rw [hmul]; simp [Complex.real_smul, one_div]
  have heq : (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
      (1 / (((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) - 1)) * (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) /
        (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1)) =
      (x : ℂ) ^ ((σ : ℂ) + 1) * h (Real.log x) := by
    rw [← hchg, mul_left_comm ((x : ℂ) ^ ((σ : ℂ) + 1))]
    congr 1; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hpow : (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 1) =
        (x : ℂ) ^ ((σ : ℂ) + 1) * Complex.exp (Complex.I * u * Real.log x) := by
      rw [show ((σ : ℂ) + Complex.I * u + 1) = ((σ : ℂ) + 1) + Complex.I * u by ring,
        Complex.cpow_add _ _ hxC]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx0.le]
      congr 1; ring
    have ha_eq : ((σ : ℂ) + Complex.I * ((u : ℂ) + (t : ℂ))) - 1 = (σ : ℂ) + Complex.I * u - a := by
      dsimp [a]; ring
    dsimp only; rw [hpow, ha_eq]; simp only [one_div, div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  simp only [h, if_pos (Real.log_nonneg hx)]
  have h1 : ‖(x : ℂ) ^ ((σ : ℂ) + 1) * (cA * Complex.exp ((a - σ) * Real.log x))‖ ≤ x ^ 2 / |t| ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 1).re = σ + 1 by simp,
      Complex.norm_exp, show ((a - σ) * (Real.log x : ℂ)).re = (1 - σ) * Real.log x by simp [a]]
    have hprod : x ^ (σ + 1) * Real.exp ((1 - σ) * Real.log x) = x ^ 2 := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 1) + (1 - σ) * Real.log x =
        Real.log x * ((2 : ℕ) : ℝ) by push_cast; ring, ← Real.rpow_def_of_pos hx0, Real.rpow_natCast]
    have hcA : ‖cA‖ ≤ 1 / |t| ^ 2 := by
      dsimp only [cA]; rw [norm_div, norm_one, norm_mul]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc |t| ^ 2 = |t| * |t| := sq |t|
        _ ≤ ‖a‖ * ‖a + 1‖ := by gcongr
    calc x ^ (σ + 1) * (‖cA‖ * Real.exp ((1 - σ) * Real.log x))
        = (x ^ (σ + 1) * Real.exp ((1 - σ) * Real.log x)) * ‖cA‖ := by ring
      _ = x ^ 2 * ‖cA‖ := by rw [hprod]
      _ ≤ x ^ 2 * (1 / |t| ^ 2) := mul_le_mul_of_nonneg_left hcA (by positivity)
      _ = x ^ 2 / |t| ^ 2 := by ring
  have h2 : ‖(x : ℂ) ^ ((σ : ℂ) + 1) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x))‖ ≤ x / |t| := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 1).re = σ + 1 by simp,
      Complex.norm_exp, show (-(σ : ℂ) * (Real.log x : ℂ)).re = -σ * Real.log x by simp]
    have hprod : x ^ (σ + 1) * Real.exp (-σ * Real.log x) = x := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 1) + -σ * Real.log x = Real.log x by ring,
        Real.exp_log hx0]
    have hc0 : ‖c0‖ ≤ 1 / |t| := by
      dsimp only [c0]; rw [norm_neg, norm_div, norm_one]; exact one_div_le_one_div_of_le (by linarith) ha_ge
    calc x ^ (σ + 1) * (‖c0‖ * Real.exp (-σ * Real.log x))
        = (x ^ (σ + 1) * Real.exp (-σ * Real.log x)) * ‖c0‖ := by ring
      _ = x * ‖c0‖ := by rw [hprod]
      _ ≤ x * (1 / |t|) := mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ = x / |t| := by ring
  have h3 : ‖(x : ℂ) ^ ((σ : ℂ) + 1) * (c1 * Complex.exp (-((σ : ℂ) + 1) * Real.log x))‖ ≤ x / |t| := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((σ : ℂ) + 1).re = σ + 1 by simp,
      Complex.norm_exp, show (-((σ : ℂ) + 1) * (Real.log x : ℂ)).re = -(σ + 1) * Real.log x by simp]
    have hprod : x ^ (σ + 1) * Real.exp (-(σ + 1) * Real.log x) = 1 := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, show Real.log x * (σ + 1) + -(σ + 1) * Real.log x = 0 by ring,
        Real.exp_zero]
    have hc1 : ‖c1‖ ≤ 1 / |t| := by
      dsimp only [c1]; rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by linarith) ha1_ge
    calc x ^ (σ + 1) * (‖c1‖ * Real.exp (-(σ + 1) * Real.log x))
        = (x ^ (σ + 1) * Real.exp (-(σ + 1) * Real.log x)) * ‖c1‖ := by ring
      _ = 1 * ‖c1‖ := by rw [hprod]
      _ ≤ x * (1 / |t|) := mul_le_mul hx hc1 (norm_nonneg _) (by positivity)
      _ = x / |t| := by ring
  rw [mul_add, mul_add]
  have t1 := norm_add_le
    ((x : ℂ) ^ ((σ : ℂ) + 1) * (cA * Complex.exp ((a - σ) * Real.log x)) +
     (x : ℂ) ^ ((σ : ℂ) + 1) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x)))
    ((x : ℂ) ^ ((σ : ℂ) + 1) * (c1 * Complex.exp (-((σ : ℂ) + 1) * Real.log x)))
  have t2 := norm_add_le
    ((x : ℂ) ^ ((σ : ℂ) + 1) * (cA * Complex.exp ((a - σ) * Real.log x)))
    ((x : ℂ) ^ ((σ : ℂ) + 1) * (c0 * Complex.exp (-(σ : ℂ) * Real.log x)))
  have hx_nn : 0 ≤ x / |t| := by positivity
  have h4x : 4 * x / |t| = 4 * (x / |t|) := by ring
  linarith

end TwistedPerron1

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  ⟨fun x σ t hx hσ1 _ => TwistedPerron1.perron1_twisted_psi1 x σ t hx hσ1,
   fun x σ t hx hσ1 _ ht => TwistedPerron1.perron1_twisted_pole x σ t hx hσ1 ht⟩
