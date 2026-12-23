import OMAStatements.S_mo_320675

open OMA.S_mo_320675
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_320675.main := by
  constructor
  · intro k U p Dp hinj hderiv hdet A hA hAU
    have hderiv_A : ∀ z ∈ A, HasFDerivWithinAt p (Dp z) A z :=
      fun z hz => (hderiv z (hAU hz)).hasFDerivWithinAt
    have hinj_A : Set.InjOn p A := hinj.mono hAU
    have hpos : ∀ z ∈ A, 0 < |(Dp z).det| := fun z hz => abs_pos.mpr (hdet z (hAU hz))
    have hmeas : volume (p '' A) = ∫⁻ z in A, ENNReal.ofReal |(Dp z).det| := by
      have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := (volume : Measure (Fin k → ℝ))) hA hderiv_A hinj_A (fun _ => 1)
      simpa using h
    refine ⟨hpos, hmeas, ?_⟩
    rw [hmeas]
    have haemeas : AEMeasurable (fun z => ENNReal.ofReal |(Dp z).det|) (volume.restrict A) :=
      aemeasurable_ofReal_abs_det_fderivWithin volume hA hderiv_A
    rw [lintegral_eq_zero_iff' haemeas]
    constructor
    · intro hzero
      have hpos_ae : ∀ᵐ z ∂(volume.restrict A), ENNReal.ofReal |(Dp z).det| ≠ 0 := by
        filter_upwards [ae_restrict_mem hA] with z hz
        exact (ENNReal.ofReal_pos.mpr (hpos z hz)).ne'
      have hfalse : ∀ᵐ z ∂(volume.restrict A), False := by
        filter_upwards [hzero, hpos_ae] with z hz1 hz2
        exact hz2 hz1
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, Set.setOf_true, Measure.restrict_apply_univ] at hfalse
      exact hfalse
    · intro hvol
      have hzero_meas : (volume.restrict A : Measure (Fin k → ℝ)) = 0 := by
        rw [Measure.restrict_eq_zero]; exact hvol
      rw [hzero_meas, ae_zero]
      exact Filter.eventually_bot
  · intro k l U φ Dφ hinj hderiv hdet E hE hEU
    haveI : Measure.IsAddHaarMeasure (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have hderiv_E : ∀ z ∈ E, HasFDerivWithinAt φ (Dφ z) E z :=
      fun z hz => (hderiv z (hEU hz)).hasFDerivWithinAt
    have hinj_E : Set.InjOn φ E := hinj.mono hEU
    have hpos : ∀ z ∈ E, 0 < |(Dφ z).det| := fun z hz => abs_pos.mpr (hdet z (hEU hz))
    refine ⟨hpos, ?_⟩
    have hmeas : volume (φ '' E) = ∫⁻ z in E, ENNReal.ofReal |(Dφ z).det| := by
      have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ)))) hE hderiv_E hinj_E (fun _ => 1)
      simpa using h
    rw [hmeas, ← lintegral_indicator hE]
    have haemeas : AEMeasurable (E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|))
        ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Fin l → ℝ))) := by
      have h1 : AEMeasurable (fun z => ENNReal.ofReal |(Dφ z).det|) (volume.restrict E) :=
        aemeasurable_ofReal_abs_det_fderivWithin volume hE hderiv_E
      exact (aemeasurable_indicator_iff hE).mpr h1
    exact lintegral_prod _ haemeas
