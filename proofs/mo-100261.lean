import OMAStatements.S_mo_100261
open OMA.S_mo_100261 Set MeasureTheory
open scoped Pointwise
theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hBc hB hμ hv0 hv1 t
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Real.rpow_lt_one hv0.le hv1 (by positivity)).ne'
  refine ⟨⟨by simpa using hμ⟩, fun c hc => ⟨(hBc.smul t).vadd _, (hB.smul t).vadd _, ?_, ?_⟩, fun p _ => ?_⟩
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact hB hc hb (sub_nonneg.mpr (Real.rpow_lt_one hv0.le hv1 (by positivity)).le) ht0.le (by ring)
  · rw [sample, measure_vadd, Measure.addHaar_smul, hμ, mul_one,
      show t ^ Module.finrank ℝ E = v by dsimp [t]; rw [one_div]; exact Real.rpow_inv_natCast_pow hv0.le hn.ne',
      abs_of_pos hv0]
  · rw [Measure.restrict_apply' hBc.measurableSet]
    congr 1; ext c
    simp only [sample, mem_inter_iff, mem_ofPred_eq, mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨_, ⟨b, hb, rfl⟩, rfl⟩, hc⟩
      exact ⟨hc, b, hb, by rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]⟩
    · rintro ⟨hc, b, hb, rfl⟩
      exact ⟨⟨t • b, ⟨b, hb, rfl⟩, by rw [smul_smul, mul_inv_cancel₀ h1t, one_smul, sub_add_cancel]⟩, hc⟩
