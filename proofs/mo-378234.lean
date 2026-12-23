import OMAStatements.S_mo_378234

-- Problem: mo-378234
-- Credit: @Aryan-Poonacha

open MeasureTheory Filter Topology

-- As in #81428 and https://mathoverflow.net/a/378278, take an indicator
-- of positive measure. The removed dense sequence forces every approximant to vanish.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378234.main) := by
  intro h
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin 1))
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hB : 0 < volume B := Metric.measure_closedBall_pos _ _ one_pos
  have h0 : volume (Set.range u) = 0 := (Set.countable_range u).measure_zero _
  obtain ⟨U, hs, ho, hU⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) _ _ (h0 ▸ hB)
  let E := B \ U
  have hc : IsCompact E := (isCompact_closedBall _ _).diff ho
  have he : 0 < volume E := (tsub_pos_of_lt hU).trans_le le_measure_sdiff
  let f := E.indicator (fun _ => (1 : ℂ))
  have hf : Function.support f = E := by
    rw [Set.support_indicator, Function.support_const one_ne_zero, Set.inter_univ]
  have ht : tsupport f = E := by rw [tsupport, hf, hc.isClosed.closure_eq]
  have hm : MemLp f 2 :=
    memLp_indicator_const 2 hc.measurableSet _ (Or.inr hc.measure_lt_top.ne)
  obtain ⟨g, hlim, hsub⟩ := h 1 f hm (by rwa [HasCompactSupport, ht])
  have hg (k) : ⇑(g k) = 0 := by
    apply hu.equalizer (g k).continuous continuous_const
    funext i
    change g k (u i) = 0
    apply image_eq_zero_of_notMem_tsupport
    rw [ht] at hsub
    exact fun hi => (hsub k hi).2 (hs ⟨i, rfl⟩)
  simp only [hg, sub_zero] at hlim
  have hz : eLpNorm f 2 volume = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [eLpNorm_eq_zero_iff hm.1 (by norm_num), Filter.EventuallyEq, ae_iff] at hz
  exact he.ne' (hf ▸ (show volume (Function.support f) = 0 from hz))
