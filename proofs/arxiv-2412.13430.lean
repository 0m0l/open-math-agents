import OMAStatements.S_arxiv_2412_13430

open MeasureTheory Set
open OMA.S_arxiv_2412_13430

private lemma hasSecondMoment_mix {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  haveI : IsProbabilityMeasure ν := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · unfold mix
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]
    norm_num
  · unfold mix
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hform μ ν hμ hν
  rw [hform μ ν hμ hν, ← Real.norm_eq_abs]
  set M : ℝ := sSup (derivativeNorms D)
  set σ : SignedMeasure (EuclideanSpace ℝ (Fin d)) := signedDiff μ ν hμ hν
  have hM0 : 0 ≤ M := by
    have hmem : |D μ 0| ∈ derivativeNorms D := ⟨μ, hμ, 0, rfl⟩
    exact (abs_nonneg _).trans (le_csSup hbdd hmem)
  have hvar : σ.variation = σ.totalVariation := (SignedMeasure.totalVariation_eq_variation σ).symm
  haveI : IsFiniteMeasure σ.variation := by
    rw [hvar]
    infer_instance
  have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    simp only [ContinuousLinearMap.mul_apply', norm_mul, one_mul, le_refl]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖signedIntegral σ (D (mix t μ ν))‖ ≤ M * σ.totalVariation.real univ := by
    intro t ht
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hmix : HasSecondMoment (mix t μ ν) := hasSecondMoment_mix hμ hν ht.1.le ht.2
    have hpt : ∀ᵐ x ∂σ.variation, ‖D (mix t μ ν) x‖ ≤ M :=
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact le_csSup hbdd ⟨mix t μ ν, hmix, x, rfl⟩
    have hint := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
      (B := ContinuousLinearMap.mul ℝ ℝ) hpt
    have htv_nonneg : 0 ≤ σ.totalVariation.real univ := ENNReal.toReal_nonneg
    have hmul : M * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real univ ≤
        M * σ.totalVariation.real univ := by
      rw [hvar]
      calc M * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.totalVariation.real univ
          ≤ M * 1 * σ.totalVariation.real univ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hM0) htv_nonneg
        _ = M * σ.totalVariation.real univ := by ring
    exact hint.trans hmul
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hres
