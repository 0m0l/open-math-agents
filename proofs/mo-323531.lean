import OMAStatements.S_mo_323531
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter MeasureTheory OMA.S_mo_323531
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_323531.main := by
  intro l h _ hh f hf _ hdiv _ _ _ _ _
  let m := curveModulus (imageFamily (rectInclusion l h) (verticalFamily l h))
  let M (n : ℕ) := curveModulus (imageFamily (f n) (verticalFamily l h))
  change Tendsto M atTop (𝓝 ⊤) at hdiv
  change ∃ b : ℕ → ℝ≥0, Tendsto b atTop (𝓝 0) ∧ ∀ n, m ≤ (b n : ℝ≥0∞) * M n
  have hm : m ≠ ⊤ := by
    let R := Ioc (-1 : ℝ) (l + 1) ×ˢ Ioc (-1 : ℝ) (h + 1)
    let H := ENNReal.ofReal h
    let ρ : ℝ × ℝ → ℝ≥0∞ := R.indicator fun _ => H⁻¹
    have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
    have hH : H ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
    have hadm : ∀ c ∈ imageFamily (rectInclusion l h) (verticalFamily l h), ∀ hc : curveLength c < ⊤,
        1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ ((extendCurve c t).re, (extendCurve c t).im) ∂arcLengthMeasure c hc := by
      rintro _ ⟨c, ⟨hb, ht⟩, rfl⟩ hc
      let d := (rectInclusion l h).comp c
      have him0 : (extendCurve d 0).im = 0 := by simpa [d, extendCurve, rectInclusion, projIcc_left] using hb
      have him1 : (extendCurve d 1).im = h := by simpa [d, extendCurve, rectInclusion, projIcc_right] using ht
      have hd : H ≤ edist (extendCurve d 1) (extendCurve d 0) := by
        rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal <| by
          simpa [Complex.sub_im, him0, him1, abs_of_pos hh] using Complex.abs_im_le_norm (extendCurve d 1 - extendCurve d 0)
      have hlen : H ≤ arcLengthMeasure d hc (Ioc (0 : ℝ) 1) := by
        rw [arcLengthMeasure, StieltjesFunction.measure_Ioc]
        change H ≤ ENNReal.ofReal (variationOnFromTo (extendCurve d) univ 0 1 - variationOnFromTo (extendCurve d) univ 0 0)
        rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one, univ_inter,
          ENNReal.ofReal_toReal ((eVariationOn.mono _ (subset_univ _)).trans_lt hc).ne]
        exact hd.trans (eVariationOn.edist_le _ (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one))
      have heq (t : ℝ) : ρ ((extendCurve d t).re, (extendCurve d t).im) = H⁻¹ := indicator_of_mem (by
        obtain ⟨⟨hre0, hre⟩, ⟨him0, him⟩⟩ := (c (projIcc 0 1 zero_le_one t)).property
        have hneg : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
        exact ⟨⟨hneg.trans_le hre0, hre.trans (le_add_of_nonneg_right zero_le_one)⟩,
          ⟨hneg.trans_le him0, him.trans (le_add_of_nonneg_right zero_le_one)⟩⟩) _
      change 1 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ρ ((extendCurve d t).re, (extendCurve d t).im) ∂arcLengthMeasure d hc
      simp_rw [heq, setLIntegral_const]
      exact (ENNReal.inv_mul_cancel hH ENNReal.ofReal_ne_top).symm.trans_le (mul_le_mul_right hlen _)
    have hcost : (∫⁻ z, ρ z ^ 2 ∂planarArea) ≤ (H⁻¹) ^ 2 * planarArea R := by
      rw [← lintegral_indicator_const hR]; exact lintegral_mono fun z => by by_cases hz : z ∈ R <;> simp [ρ, hz]
    have harea : planarArea R < ⊤ := by
      simp only [R, planarArea, Measure.prod_prod, StieltjesFunction.measure_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hρ : Measurable ρ := measurable_const.indicator hR
    have hcm : m ≤ (H⁻¹) ^ 2 * planarArea R := by
      unfold m curveModulus
      exact iInf_le_of_le ρ (iInf_le_of_le hρ (iInf_le_of_le hadm hcost))
    exact (lt_of_le_of_lt hcm (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr hH).lt_top) harea)).ne
  by_cases hm0 : m = 0
  · exact ⟨fun _ => 0, tendsto_const_nhds, by simp [hm0]⟩
  have hM (n : ℕ) : M n ≠ 0 ∧ M n ≠ ⊤ := by
    obtain ⟨K, _, hK⟩ := (hf n).2
    obtain ⟨hlo, hhi⟩ := hK (verticalFamily l h)
    change m ≤ (K : ℝ≥0∞) * M n at hlo; change M n ≤ (K : ℝ≥0∞) * m at hhi
    exact ⟨fun h0 => hm0 (nonpos_iff_eq_zero.mp (by simpa [h0] using hlo)),
      (hhi.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hm.lt_top)).ne⟩
  refine ⟨fun n => (m / M n).toNNReal, ?_, fun n => ?_⟩
  · simpa only [Function.comp_def, ENNReal.toNNReal_zero] using
      (ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp (by simpa using ENNReal.Tendsto.const_div (a := m) hdiv (Or.inr hm))
  · obtain ⟨h0, ht⟩ := hM n
    rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hm h0), div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]
