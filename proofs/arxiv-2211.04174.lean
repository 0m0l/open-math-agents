import OMAStatements.S_arxiv_2211_04174
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

lemma OMA.P2211.deriv (μ : ℝ) (v : NNReal) (hv : v ≠ 0) (y : ℝ) :
    HasDerivAt (fun y => -((v : ℝ) * gaussianPDFReal μ v y)) ((y - μ) * gaussianPDFReal μ v y) y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun y : ℝ => -(y - μ) ^ 2 / (2 * (v : ℝ))) (-(2 * (y - μ)) / (2 * (v : ℝ))) y := by
    have h := (((hasDerivAt_id y).sub_const μ).pow 2).neg.div_const (2 * (v : ℝ))
    exact h.congr_deriv (by simp)
  have h2 := ((h1.exp.const_mul (√(2 * Real.pi * v))⁻¹).const_mul (v : ℝ)).neg
  simp only [gaussianPDFReal]
  refine h2.congr_deriv ?_
  field_simp

lemma OMA.P2211.integrable (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    Integrable (fun y => (y - μ) * gaussianPDFReal μ v y) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hb : (0 : ℝ) < 1 / (2 * v) := by positivity
  have := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right μ).const_mul (√(2 * Real.pi * v))⁻¹
  convert this using 2 with y
  simp only [gaussianPDFReal]
  rw [show -(y - μ) ^ 2 / (2 * (v : ℝ)) = -(1 / (2 * v)) * (y - μ) ^ 2 by ring]
  ring

lemma OMA.P2211.lim_top (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    Tendsto (fun y => -((v : ℝ) * gaussianPDFReal μ v y)) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hsq : Tendsto (fun y : ℝ => (y - μ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id
      |>.congr (fun y => by simp [sub_eq_add_neg]))
  have h : Tendsto (fun y : ℝ => -(y - μ) ^ 2 / (2 * (v : ℝ))) atTop atBot := by
    have := (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity : (0 : ℝ) < 2 * v)
    exact this
  have := ((Real.tendsto_exp_atBot.comp h).const_mul ((v : ℝ) * (√(2 * Real.pi * v))⁻¹)).neg
  simp only [mul_zero, neg_zero] at this
  convert this using 2 with y
  simp [gaussianPDFReal, Function.comp]
  ring

lemma OMA.P2211.lim_bot (μ : ℝ) (v : NNReal) (hv : v ≠ 0) :
    Tendsto (fun y => -((v : ℝ) * gaussianPDFReal μ v y)) atBot (𝓝 0) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hsq : Tendsto (fun y : ℝ => (y - μ) ^ 2) atBot atTop := by
    have h0 : Tendsto (fun y : ℝ => y - μ) atBot atBot :=
      tendsto_atBot_add_const_right _ (-μ) tendsto_id |>.congr (fun y => by simp [sub_eq_add_neg])
    exact (tendsto_pow_atTop (n := 2) (by norm_num)).comp (tendsto_neg_atBot_atTop.comp h0)
      |>.congr (fun y => by simp only [Function.comp]; ring)
  have h : Tendsto (fun y : ℝ => -(y - μ) ^ 2 / (2 * (v : ℝ))) atBot atBot := by
    have := (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity : (0 : ℝ) < 2 * v)
    exact this
  have := ((Real.tendsto_exp_atBot.comp h).const_mul ((v : ℝ) * (√(2 * Real.pi * v))⁻¹)).neg
  simp only [mul_zero, neg_zero] at this
  convert this using 2 with y
  simp [gaussianPDFReal, Function.comp]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_04174.main := by
  intro μ v hv x
  have hI : (∫ y in Set.Ioi x, (y - μ) * gaussianPDFReal μ v y) = (v : ℝ) * gaussianPDFReal μ v x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => OMA.P2211.deriv μ v hv y)
      (OMA.P2211.integrable μ v hv).integrableOn (OMA.P2211.lim_top μ v hv)]
    ring
  refine ⟨hI, ?_, ?_⟩
  · rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => OMA.P2211.deriv μ v hv y)
      (OMA.P2211.integrable μ v hv).integrableOn (OMA.P2211.lim_bot μ v hv)]
    ring
  · rw [hI]
    have := gaussianPDFReal_pos μ v x hv
    field_simp
