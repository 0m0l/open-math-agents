import OMAStatements.S_mo_241868

open MeasureTheory Set OMA.S_mo_241868
open scoped ENNReal NNReal

namespace OMA.S_mo_241868.Proof

private lemma integral_top {c : ℝ} (hc : 0 < c) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c / t)) = ⊤ := by
  by_contra h
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t : ℝ => c / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (div_pos hc ht).le
  have hi : IntegrableOn (fun t : ℝ => c / t) (Ioi (0 : ℝ)) := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr h)⟩
    exact (measurable_const.div measurable_id).aestronglyMeasurable
  apply not_integrableOn_Ioi_inv (a := 0)
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') (fun t : ℝ => t⁻¹)).mp
  simpa only [IntegrableOn, div_eq_mul_inv] using hi

private lemma tail {c : ℝ≥0} {s : ℝ} (hs : 0 < s) :
    scalarTail (scalarDensity c) s = ENNReal.ofReal ((c : ℝ) / s) := by
  have hset : {x : ℝ | 0 < x ∧ s < scalarDensity c x} = Ioo (0 : ℝ) ((c : ℝ) / s) := by
    ext x
    change (0 < x ∧ s < (c : ℝ) / x) ↔ (0 < x ∧ x < (c : ℝ) / s)
    apply and_congr_right
    intro hx
    rw [lt_div_iff₀ hx, lt_div_iff₀ hs, mul_comm]
  rw [scalarTail, hset, Real.volume_Ioo, sub_zero]

private lemma tail_zero {c : ℝ≥0} (hc : 0 < c) :
    scalarTail (scalarDensity c) 0 = ⊤ := by
  have hset : {x : ℝ | 0 < x ∧ 0 < scalarDensity c x} = Ioi (0 : ℝ) := by
    ext x
    exact ⟨fun h => h.1, fun hx => ⟨hx, div_pos (NNReal.coe_pos.mpr hc) hx⟩⟩
  rw [scalarTail, hset, Real.volume_Ioi]

private lemma singular {c : ℝ≥0} (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    scalarSingular (scalarDensity c) t = ENNReal.ofReal ((c : ℝ) / t) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  unfold scalarSingular
  apply le_antisymm
  · apply sInf_le
    refine ⟨(c : ℝ) / t, (div_pos hc' ht).le, rfl, ?_⟩
    rw [tail (div_pos hc' ht), show (c : ℝ) / ((c : ℝ) / t) = t by field_simp]
  · apply le_sInf
    rintro b ⟨s, hs, rfl, hle⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [tail_zero hc] at hle
      exact absurd (top_unique hle) ENNReal.ofReal_ne_top
    rw [tail hs', ENNReal.ofReal_le_ofReal_iff ht.le, div_le_iff₀ hs'] at hle
    apply ENNReal.ofReal_le_ofReal
    rwa [div_le_iff₀ ht, mul_comm]

private lemma projection {c : ℝ≥0} (hc : 0 < c) (s : ℝ) (hs : 0 < s) :
    ¬ scalarHomogeneous (scalarProjection (scalarDensity c) s) := by
  intro h
  have ha := h 2 (by norm_num)
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at ha
  have hz : scalarTail (scalarDensity c) s = 0 := by
    unfold scalarTail
    refine measure_mono_null ?_ ha
    intro x hx he
    have he' := he hx.1
    simp only [scalarProjection, if_pos hx.2] at he'
    split at he' <;> norm_num at he'
  rw [tail hs] at hz
  exact (ENNReal.ofReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hc) hs)).ne' hz

end OMA.S_mo_241868.Proof

open OMA.S_mo_241868.Proof

theorem OMA.solution : type_of% @OMA.S_mo_241868.main := by
  constructor
  · intro c μ T hμ hT
    have he : T = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((c : ℝ) / t) := by
      rw [hT, singularIntegral]
      exact setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hμ t ht)
    by_cases hc : c = 0
    · subst c
      simp [he]
    · have hp : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      rw [integral_top hp] at he
      simp [hc, he]
  · intro c hc
    refine ⟨?_, fun s hs => tail hs, singular hc, ?_,
      integral_top (NNReal.coe_pos.mpr hc), projection hc⟩
    · intro r _
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [scalarDensity, div_eq_mul_inv, mul_inv_rev]
      ring
    · unfold scalarCoreTrace singularIntegral
      exact setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (singular hc t ht).symm)
