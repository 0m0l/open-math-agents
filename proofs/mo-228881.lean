import OMAStatements.S_mo_228881
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- The variance bookkeeping: `1 + α²` is the square of `√(α² + 1)`. -/
private lemma oma228881_var (α : ℝ) :
    (1 : ℝ≥0) + NNReal.mk ((-α) ^ 2) (sq_nonneg (-α)) * 1 =
      NNReal.mk ((-Real.sqrt (α ^ 2 + 1)) ^ 2) (sq_nonneg (-Real.sqrt (α ^ 2 + 1))) * 1 := by
  apply NNReal.eq
  have h0 : (0 : ℝ) ≤ α ^ 2 + 1 := by positivity
  push_cast
  linarith [Real.sq_sqrt h0]

/-- The law of `T - α Z` for independent standard Gaussians `T`, `Z`, evaluated on a half line,
computed in two ways. -/
private lemma oma228881_key (x : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫⁻ t, gaussianReal 0 1 (Set.Iic ((t - x) / α)) ∂(gaussianReal 0 1) =
      gaussianReal 0 1 (Set.Iic (-x / Real.sqrt (α ^ 2 + 1))) := by
  have ha : 0 < Real.sqrt (α ^ 2 + 1) := by positivity
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hmulα : Measurable (fun z : ℝ => (-α) * z) := measurable_const_mul (-α)
  have hmula : Measurable (fun z : ℝ => (-Real.sqrt (α ^ 2 + 1)) * z) :=
    measurable_const_mul (-Real.sqrt (α ^ 2 + 1))
  have hIci : MeasurableSet (Set.Ici x) := measurableSet_Ici
  have hA : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ici x) := hadd hIci
  have hQ : (gaussianReal 0 1).conv ((gaussianReal 0 1).map (fun z : ℝ => (-α) * z)) =
      (gaussianReal 0 1).map (fun z : ℝ => (-Real.sqrt (α ^ 2 + 1)) * z) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
      oma228881_var α, mul_zero, mul_zero, add_zero]
  have hconv : (gaussianReal 0 1).conv ((gaussianReal 0 1).map (fun z : ℝ => (-α) * z)) =
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).map (fun z : ℝ => (-α) * z))).map
        (fun p : ℝ × ℝ => p.1 + p.2) := rfl
  have h1 : ((gaussianReal 0 1).conv ((gaussianReal 0 1).map (fun z : ℝ => (-α) * z)))
        (Set.Ici x) =
      ∫⁻ t, gaussianReal 0 1 (Set.Iic ((t - x) / α)) ∂(gaussianReal 0 1) := by
    rw [hconv, Measure.map_apply hadd hIci, Measure.prod_apply hA]
    refine lintegral_congr fun t => ?_
    have hsec : MeasurableSet (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ici x)) :=
      measurable_prodMk_left hA
    rw [Measure.map_apply hmulα hsec]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    rw [le_div_iff₀ hα]
    constructor <;> intro h <;> linarith
  have h2 : ((gaussianReal 0 1).map (fun z : ℝ => (-Real.sqrt (α ^ 2 + 1)) * z)) (Set.Ici x) =
      gaussianReal 0 1 (Set.Iic (-x / Real.sqrt (α ^ 2 + 1))) := by
    rw [Measure.map_apply hmula hIci]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    rw [le_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [← h1, hQ, h2]

/-- The same identity for the cumulative distribution function. -/
private lemma oma228881_cdf (x : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (-x / Real.sqrt (α ^ 2 + 1)) := by
  have hmeas : Measurable (fun t : ℝ => cdf (gaussianReal 0 1) ((t - x) / α)) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp
      (show Measurable (fun t : ℝ => (t - x) / α) by fun_prop)
  have hint : ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) ∂(gaussianReal 0 1) =
      (∫⁻ t, ENNReal.ofReal (cdf (gaussianReal 0 1) ((t - x) / α)) ∂(gaussianReal 0 1)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => cdf_nonneg (gaussianReal 0 1) ((t - x) / α))
      hmeas.aestronglyMeasurable
  rw [hint, cdf_eq_real (gaussianReal 0 1) (-x / Real.sqrt (α ^ 2 + 1)), measureReal_def,
    ← oma228881_key x hα]
  congr 1
  exact lintegral_congr fun t => ofReal_cdf (gaussianReal 0 1) ((t - x) / α)

/-- Passing from the Gaussian measure to Lebesgue measure with the Gaussian weight. -/
private lemma oma228881_leb (x α : ℝ) :
    ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) * Real.exp (-(t ^ 2) / 2) := by
  have h1 : ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) ∂(gaussianReal 0 1) =
      ∫ t, gaussianPDFReal 0 1 t • cdf (gaussianReal 0 1) ((t - x) / α) :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  have h2 : ∫ t, (Real.sqrt (2 * Real.pi))⁻¹ *
        (cdf (gaussianReal 0 1) ((t - x) / α) * Real.exp (-(t ^ 2) / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) * Real.exp (-(t ^ 2) / 2) :=
    integral_const_mul _ _
  rw [h1, ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have e1 : gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [gaussianPDFReal]
  simp only [smul_eq_mul, e1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_228881.main := by
  constructor
  · intro t ht
    have hlim_top : ∀ u : ℝ, 0 < u →
        Tendsto (fun α : ℝ => u / α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      intro u hu
      have h : Tendsto (fun α : ℝ => u * α⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop hu
      simpa only [div_eq_mul_inv] using h
    have hlim_bot : ∀ u : ℝ, u < 0 →
        Tendsto (fun α : ℝ => u / α) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      intro u hu
      have h := Filter.tendsto_neg_atTop_atBot.comp (hlim_top (-u) (neg_pos.mpr hu))
      simpa only [Function.comp_def, neg_div, neg_neg] using h
    by_cases htp : 0 < t
    · rw [if_pos htp]
      exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hlim_top t htp)
    · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt htp) ht
      rw [if_neg htp]
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hlim_bot t htn)
  · intro x α hα
    have hc : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h := oma228881_leb x α
    rw [oma228881_cdf x hα] at h
    show ∫ t, cdf (gaussianReal 0 1) ((t - x) / α) * Real.exp (-(t ^ 2) / 2) =
      Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) (-x / Real.sqrt (α ^ 2 + 1))
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
