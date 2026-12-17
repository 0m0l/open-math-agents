import OMAStatements.S_mo_237367
import Mathlib

open MeasureTheory ProbabilityTheory NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  haveI hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  haveI hc : IsProbabilityMeasure OMA.S_mo_237367.clockMeasure :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
  · intro μ hμ
    constructor
    · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp
    · intro a
      have hset : {p : Ω × ℝ≥0 | a < p.2} = Set.univ ×ˢ {ξ : ℝ≥0 | a < ξ} := by ext p; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul]
      unfold OMA.S_mo_237367.clockMeasure
      have hms : MeasurableSet {ξ : ℝ≥0 | a < ξ} := measurableSet_Ioi
      rw [Measure.map_apply measurable_real_toNNReal hms]
      have : Real.toNNReal ⁻¹' {ξ : ℝ≥0 | a < ξ} = Set.Ioi (a : ℝ) := by
        ext x; simp [Real.lt_toNNReal_iff_coe_lt]
      rw [this, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
        cdf_expMeasure_eq one_pos, if_pos (NNReal.coe_nonneg a), one_mul]
      have he : Real.exp (-(a : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1
      ring
  · intro s ω ξ
    rfl
