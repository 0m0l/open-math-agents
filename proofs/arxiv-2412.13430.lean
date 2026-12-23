import OMAStatements.S_arxiv_2412_13430
import Mathlib
-- Credit: @Oceanswave
-- Each intermediate mixture has finite second moment. The uniform bound
-- therefore applies pointwise, first to the signed integral and then in time.
open OMA.S_arxiv_2412_13430 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D bounded formula μ ν hμ hν
  let _ := hμ.1
  let _ := hν.1
  let K := sSup (derivativeNorms D)
  let σ := signedDiff μ ν hμ hν
  have tv : σ.totalVariation = σ.variation := SignedMeasure.totalVariation_eq_variation _
  have : IsFiniteMeasure σ.variation := by rw [← tv]; infer_instance
  have mixture {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : HasSecondMoment (mix t μ ν) := by
    constructor
    · constructor
      simp only [mix,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      norm_num
    · simp only [mix,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩
  have at_time (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
      ‖signedIntegral σ (D (mix t μ ν))‖ ≤ K * σ.totalVariation.real univ := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have bound (x) : ‖D (mix t μ ν) x‖ ≤ K :=
      le_csSup bounded ⟨mix t μ ν,mixture ht.1.le ht.2,x,rfl⟩
    have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
      (B := ContinuousLinearMap.mul ℝ ℝ) (Filter.Eventually.of_forall bound)
    simpa [signedIntegral,tv] using h
  rw [formula μ ν hμ hν]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const at_time
