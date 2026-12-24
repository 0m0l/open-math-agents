import OMAStatements.S_mo_320675
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Group.Measure

open OMA.S_mo_320675
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_320675.main := by
  constructor
  · intro k U p Dp hinj hder hdet A hA hAU
    have hwithin : ∀ z ∈ A, HasFDerivWithinAt p (Dp z) A z :=
      fun z hz => (hder z (hAU hz)).hasFDerivWithinAt
    have hpos : ∀ z ∈ A, 0 < |(Dp z).det| :=
      fun z hz => abs_pos.mpr (hdet z (hAU hz))
    have hchange :=
      lintegral_abs_det_fderiv_eq_addHaar_image volume hA hwithin
        (hinj.mono hAU)
    refine ⟨hpos, hchange.symm, ?_⟩
    rw [← hchange]
    constructor
    · intro hzero
      have hmeas := aemeasurable_ofReal_abs_det_fderivWithin volume hA hwithin
      have hae := (lintegral_eq_zero_iff' hmeas).mp hzero
      have hfalse : ∀ᵐ z ∂volume.restrict A, False := by
        filter_upwards [ae_restrict_mem hA, hae] with z hz hzero'
        exact (ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z hz))) hzero'
      have huniv : (volume.restrict A) Set.univ = 0 := by
        simpa only [ae_iff, not_false_eq_true, Set.setOf_true] using hfalse
      rwa [Measure.restrict_apply_univ] at huniv
    · intro hzero
      rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
  · intro k l U φ Dφ hinj hder hdet E hE hEU
    letI : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → ℝ))
        (volume : Measure (Fin l → ℝ))
    have hwithin : ∀ z ∈ E, HasFDerivWithinAt φ (Dφ z) E z :=
      fun z hz => (hder z (hEU hz)).hasFDerivWithinAt
    refine ⟨fun z hz => abs_pos.mpr (hdet z (hEU hz)), ?_⟩
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hE hwithin (hinj.mono hEU),
      ← lintegral_indicator hE]
    apply lintegral_prod
    have heq : E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|) =
        E.indicator (fun z => ENNReal.ofReal |(fderiv ℝ φ z).det|) := by
      funext z
      by_cases hz : z ∈ E
      · simp only [Set.indicator_of_mem hz, (hder z (hEU hz)).fderiv]
      · simp only [Set.indicator_of_notMem hz]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ φ)))).indicator hE |>.aemeasurable
