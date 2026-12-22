import OMAStatements.S_arxiv_1911_12994

-- Problem: An obstruction to small-time controllability of the bilinear Schr{ö}dinger equation
-- Upstream: formal-conjectures statements/arxiv-1911.12994.lean:0 (declaration OMA.S_arxiv_1911_12994.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have hle : ∀ (x : M) (t0 : ℝ≥0), (∀ t ∈ Set.Icc (0 : ℝ≥0) t0, J (x, t) ≠ 0) →
      (t0 : ℝ≥0∞) ≤ OMA.S_arxiv_1911_12994.firstZero J x := by
    intro x t0 hno
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have : t < t0 := ENNReal.coe_lt_coe.1 hlt
    exact hno t ⟨(by simp), this.le⟩ ht
  have hge : ∀ (x : M) (t0 : ℝ≥0), (t0 : ℝ≥0∞) < OMA.S_arxiv_1911_12994.firstZero J x →
      ∀ t ∈ Set.Icc (0 : ℝ≥0) t0, J (x, t) ≠ 0 := by
    intro x t0 hlt t ht hz
    have : OMA.S_arxiv_1911_12994.firstZero J x ≤ (t : ℝ≥0∞) :=
      sInf_le ⟨t, hz, rfl⟩
    have h2 : (t : ℝ≥0∞) ≤ t0 := by exact_mod_cast ht.2
    exact absurd (lt_of_lt_of_le hlt (this.trans h2)) (lt_irrefl _)
  have hpos : ∀ x, 0 < OMA.S_arxiv_1911_12994.firstZero J x := by
    intro x
    have hc : Continuous (fun t : ℝ≥0 => J (x, t)) := hJ.comp (Continuous.prodMk_right x)
    have hev : ∀ᶠ t in nhds (0 : ℝ≥0), J (x, t) ≠ 0 :=
      hc.continuousAt.eventually_ne (by simp [h0])
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨1, zero_lt_one⟩
    have hu' : (0 : ℝ≥0) < u := hu
    obtain ⟨t0, ht0, ht0u⟩ := exists_between hu'
    have := hle x t0 (fun t ht => hsub ⟨(by simp), lt_of_le_of_lt ht.2 ht0u⟩)
    exact lt_of_lt_of_le (by exact_mod_cast ht0) this
  have hlsc : LowerSemicontinuous (OMA.S_arxiv_1911_12994.firstZero J) := by
    intro x0 y hy
    obtain ⟨t0, hyt, ht0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
    have hno := hge x0 t0 ht0
    have hev : ∀ᶠ x in nhds x0, ∀ t ∈ Set.Icc (0 : ℝ≥0) t0, J (x, t) ≠ 0 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
      intro t ht
      exact hJ.continuousAt.eventually_ne (hno t ht)
    filter_upwards [hev] with x hx
    exact lt_of_lt_of_le hyt (hle x t0 hx)
  refine ⟨hpos, hlsc, ?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x, hxK, hmin⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hpos x)
  refine ⟨r, by exact_mod_cast hr0, fun z hz => ?_⟩
  exact hr.le.trans (hmin hz)
