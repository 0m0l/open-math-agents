import OMAStatements.S_mo_241868

open MeasureTheory Set OMA.S_mo_241868
open scoped ENNReal NNReal

namespace OMA.P_mo_241868

lemma reciprocal_integral_top :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹) = ⊤ := by
  by_contra h
  apply not_integrableOn_Ioi_inv (a := (0 : ℝ))
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact lt_top_iff_ne_top.mpr h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (le_of_lt (mem_Ioi.mp ht))

lemma trace_of_singular_numbers (c : ℝ≥0) (μ : ℝ → ℝ≥0∞) (T : ℝ≥0∞)
    (hμ : ∀ t : ℝ, 0 < t → μ t = ENNReal.ofReal ((c : ℝ) / t))
    (hT : T = singularIntegral μ) :
    T = (if c = 0 then 0 else ⊤) ∧ (T = (c : ℝ≥0∞) ↔ c = 0) := by
  have hIntegral :
      singularIntegral μ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((c : ℝ) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hμ t (mem_Ioi.mp ht))
  have hTrace : T = if c = 0 then 0 else ⊤ := by
    rw [hT, hIntegral]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul c.coe_nonneg]
    rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal, reciprocal_integral_top,
      ENNReal.mul_top']
    simp
  refine ⟨hTrace, ?_⟩
  by_cases hc : c = 0 <;> simp [hTrace, hc]

lemma scalar_density_scale (c : ℝ≥0) (r x : ℝ) :
    scalarDensity c (r * x) = r⁻¹ * scalarDensity c x := by
  simp only [scalarDensity, div_eq_mul_inv, mul_inv_rev]
  ring

lemma scalar_tail_pos (c : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    scalarTail (scalarDensity c) s = ENNReal.ofReal ((c : ℝ) / s) := by
  have hSet : {x : ℝ | 0 < x ∧ s < scalarDensity c x} = Ioo 0 ((c : ℝ) / s) := by
    ext x
    change (0 < x ∧ s < (c : ℝ) / x) ↔ (0 < x ∧ x < (c : ℝ) / s)
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (lt_div_iff₀ hs).mpr (by
        simpa [mul_comm] using (lt_div_iff₀ hx).mp h)⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (lt_div_iff₀ hx).mpr (by
        simpa [mul_comm] using (lt_div_iff₀ hs).mp h)⟩
  rw [scalarTail, hSet, Real.volume_Ioo, sub_zero]

lemma scalar_tail_zero (c : ℝ≥0) (hc : 0 < c) :
    scalarTail (scalarDensity c) 0 = ⊤ := by
  have hSet : {x : ℝ | 0 < x ∧ 0 < scalarDensity c x} = Ioi 0 := by
    ext x
    change (0 < x ∧ 0 < (c : ℝ) / x) ↔ 0 < x
    exact ⟨And.left, fun hx => ⟨hx, div_pos (by exact_mod_cast hc) hx⟩⟩
  rw [scalarTail, hSet, Real.volume_Ioi]

lemma scalar_singular_eq (c : ℝ≥0) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    scalarSingular (scalarDensity c) t = ENNReal.ofReal ((c : ℝ) / t) := by
  have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd : 0 < (c : ℝ) / t := div_pos hcReal ht
  unfold scalarSingular
  apply le_antisymm
  · apply sInf_le
    refine ⟨(c : ℝ) / t, hd.le, rfl, ?_⟩
    rw [scalar_tail_pos c hd, div_div_cancel₀ hcReal.ne']
  · apply le_sInf
    rintro b ⟨s, hs, rfl, hbound⟩
    obtain hzero | hsPos := hs.eq_or_lt
    · subst s
      rw [scalar_tail_zero c hc] at hbound
      exact (ENNReal.ofReal_ne_top (top_le_iff.mp hbound)).elim
    · rw [scalar_tail_pos c hsPos, ENNReal.ofReal_le_ofReal_iff ht.le] at hbound
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ ht).mpr (by
        simpa [mul_comm] using (div_le_iff₀ hsPos).mp hbound)

lemma scalar_projection_not_homogeneous (c : ℝ≥0) (hc : 0 < c) {s : ℝ} (hs : 0 < s) :
    ¬ scalarHomogeneous (scalarProjection (scalarDensity c) s) := by
  intro h
  have hEq := h (1 / 2) (by norm_num)
  have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
  have hSubset : Ioo 0 ((c : ℝ) / s) ⊆
      {x : ℝ | ¬ (scalarProjection (scalarDensity c) s ((1 / 2 : ℝ) * x) =
        (1 / 2 : ℝ)⁻¹ * scalarProjection (scalarDensity c) s x)} := by
    intro x hx hxEq
    have hCut : s < scalarDensity c x := (lt_div_iff₀ hx.1).mpr (by
      simpa [mul_comm] using (lt_div_iff₀ hs).mp hx.2)
    have hCutHalf : s < scalarDensity c ((1 / 2 : ℝ) * x) := by
      rw [scalar_density_scale]
      norm_num
      linarith
    simp only [scalarProjection, if_pos hCut, if_pos hCutHalf] at hxEq
    norm_num at hxEq
  have hNull : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 ((c : ℝ) / s)) = 0 :=
    le_antisymm ((measure_mono hSubset).trans_eq (ae_iff.mp hEq)) zero_le
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
    Real.volume_Ioo, sub_zero] at hNull
  exact (ENNReal.ofReal_pos.mpr (div_pos hcReal hs)).ne' hNull

end OMA.P_mo_241868

open OMA.P_mo_241868 in
theorem OMA.solution : type_of% @OMA.S_mo_241868.main := by
  refine ⟨trace_of_singular_numbers, ?_⟩
  intro c hc
  have hSingular := fun t ht => scalar_singular_eq c hc (t := t) ht
  have hIdentity :
      scalarCoreTrace (scalarDensity c) = singularIntegral (scalarSingular (scalarDensity c)) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (hSingular t (mem_Ioi.mp ht)).symm)
  have hTrace := (trace_of_singular_numbers c _ _ hSingular hIdentity).1
  rw [if_neg hc.ne'] at hTrace
  exact ⟨fun r _ => Filter.Eventually.of_forall (scalar_density_scale c r),
    fun _ => scalar_tail_pos c, hSingular,
    hIdentity, hTrace, fun _ => scalar_projection_not_homogeneous c hc⟩
