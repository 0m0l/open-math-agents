import OMAStatements.S_mo_140950

open MeasureTheory TopologicalSpace

private lemma exists_vec_norm_gt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ v : V, ‖v‖ ≤ 1 ∧ ‖f‖ / 2 < ‖f v‖ := by
  by_contra h
  push Not at h
  have hle : ‖f‖ ≤ ‖f‖ / 2 := by
    refine f.opNorm_le_bound (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
      have h1 := h (‖v‖⁻¹ • v) hunit
      rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
      rwa [inv_mul_le_iff₀ hvpos, mul_comm] at h1
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  classical
  intro V _ _ T R μ hcond
  have : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Set.Icc 0 T) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  constructor
  · intro h
    have hconst : ∀ v : V, ∀ᵐ t ∂μ, R t v = 0 := fun v => h (fun _ => v) (memLp_const v)
    have hae : ∀ᵐ t ∂μ, ∀ v : V, R t v = 0 := by
      rcases hcond with hsep | hmeas
      · obtain ⟨D, hDc, hDd⟩ := exists_countable_dense V
        have : Countable D := hDc.to_subtype
        have haeD : ∀ᵐ t ∂μ, ∀ v : D, R t v.1 = 0 := ae_all_iff.mpr fun v => hconst v.1
        filter_upwards [haeD] with t ht v
        have hzero : (R t : V → ℝ) = fun _ => 0 :=
          Continuous.ext_on hDd (R t).continuous continuous_const fun w hw => ht ⟨w, hw⟩
        exact congrFun hzero v
      · let R' := hmeas.mk R
        have hR'sm : StronglyMeasurable R' := hmeas.stronglyMeasurable_mk
        have hR'eq : R =ᵐ[μ] R' := hmeas.ae_eq_mk
        obtain ⟨C, hCc, hCsub⟩ := hR'sm.isSeparable_range
        have : Countable C := hCc.to_subtype
        let pick : (V →L[ℝ] ℝ) → V := fun f =>
          if hf : f ≠ 0 then Classical.choose (exists_vec_norm_gt f hf) else 0
        have haeC : ∀ᵐ t ∂μ, ∀ f : C, R t (pick f.1) = 0 :=
          ae_all_iff.mpr fun f => hconst (pick f.1)
        filter_upwards [hR'eq, haeC] with t ht_eq ht_C v
        suffices hRt0 : R t = 0 by simp [hRt0]
        by_contra hne
        have hR'ne : R' t ≠ 0 := by rwa [← ht_eq]
        have hpos : 0 < ‖R' t‖ := norm_pos_iff.mpr hR'ne
        have hmem : R' t ∈ closure C := hCsub (Set.mem_range_self t)
        obtain ⟨f, hfC, hdist⟩ := Metric.mem_closure_iff.mp hmem (‖R' t‖ / 4) (by positivity)
        rw [dist_eq_norm] at hdist
        have hf_norm : 3 / 4 * ‖R' t‖ < ‖f‖ := by
          have htri : ‖R' t‖ ≤ ‖R' t - f‖ + ‖f‖ := by
            simpa using norm_add_le (R' t - f) f
          linarith
        have hfne : f ≠ 0 := norm_pos_iff.mp (by linarith)
        have hpick_spec : ‖pick f‖ ≤ 1 ∧ ‖f‖ / 2 < ‖f (pick f)‖ := by
          simp only [pick, dif_pos hfne]
          exact Classical.choose_spec (exists_vec_norm_gt f hfne)
        have hRt_pick : R' t (pick f) = 0 := by
          rw [← ht_eq]
          exact ht_C ⟨f, hfC⟩
        have hsub : f (pick f) = (f - R' t) (pick f) := by simp [hRt_pick]
        have hupper : ‖f (pick f)‖ ≤ ‖R' t - f‖ * 1 := by
          rw [hsub]
          refine ((f - R' t).le_opNorm (pick f)).trans ?_
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left hpick_spec.1 (norm_nonneg _)
        linarith
    obtain ⟨N, hSN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    refine ⟨N, hNm, hN0, fun t ht v => ?_⟩
    by_contra hne
    exact ht (hSN fun hall => hne (hall v))
  · rintro ⟨N, _, hN0, hN⟩ v _
    have hae : ∀ᵐ t ∂μ, t ∉ N := compl_mem_ae_iff.mpr hN0
    filter_upwards [hae] with t ht
    exact hN t ht (v t)
