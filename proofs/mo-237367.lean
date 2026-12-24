import OMAStatements.S_mo_237367
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_237367 in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  haveI hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  haveI hclock : IsProbabilityMeasure clockMeasure :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
  · intro μ hμ
    haveI := hμ
    refine ⟨indepFun_prod (X := id) (Y := id) measurable_id measurable_id, ?_⟩
    intro a
    have hset : {p : Ω × ℝ≥0 | a < p.2} = Set.univ ×ˢ Set.Ioi a := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
    unfold clockMeasure
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
    have hpre : Real.toNNReal ⁻¹' Set.Ioi a = (Set.Iic (a : ℝ))ᶜ := by
      ext x
      simp [Real.lt_toNNReal_iff_coe_lt]
    rw [hpre, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq one_pos,
      if_pos a.coe_nonneg, one_mul]
    have h1 : (0:ℝ) ≤ 1 - Real.exp (-(a : ℝ)) := by
      have : Real.exp (-(a : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
      linarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1]
    congr 1
    ring
  · intro s ω ξ
    rfl
