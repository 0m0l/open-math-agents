import OMAStatements.S_mo_160233
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_160233.main := by
  intro α C K A D X L R pos ha hd cont est split
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ t ≥ T, X T t < ε := by
    have tend : Tendsto (fun z : ℝ => C * z ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 α (Or.inr pos.le)).tendsto.const_mul C
      simpa only [Real.zero_rpow pos.ne', mul_zero] using h.mono_left nhdsWithin_le_nhds
    have ok : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ z < ε ∧ C * z ^ α < 1/2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε),
        tend.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
        with z hz he hc using ⟨hz,he,hc⟩
    obtain ⟨δ, hp, he, hc⟩ := ok.exists
    have hδ : 0 < δ := hp
    have lin : Tendsto (fun T => A T + K * D T) atTop (𝓝 0) := by
      simpa using ha.add (hd.const_mul K)
    filter_upwards [eventually_ge_atTop (0:ℝ), lin.eventually (gt_mem_nhds (half_pos hδ))]
      with T hT hl
    intro t ht
    refine lt_trans ?_ he
    by_contra! h
    obtain ⟨zero, cv⟩ := cont T hT
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht (cv.mono Icc_subset_Ici_self)
      (show δ ∈ Icc (X T T) (X T t) from ⟨zero.le.trans hδ.le, h⟩)
    obtain ⟨triangle, free, nonlin⟩ := est T hT s hs.1
    rw [eq] at triangle nonlin
    rw [Real.rpow_add_one hδ.ne', ← mul_assoc] at nonlin
    have tiny : C * δ ^ α < 1/2 := hc
    change A T + K * D T < δ/2 at hl
    linarith [mul_lt_mul_of_pos_right tiny hδ]
  refine ⟨small, ?_⟩
  obtain ⟨T, ht, h⟩ := ((eventually_ge_atTop (0:ℝ)).and (small 1 zero_lt_one)).exists
  obtain ⟨s, _, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    ((cont 0 le_rfl).2.mono Icc_subset_Ici_self)
  refine ⟨max (X 0 s) (X 0 T + 1), ?_⟩
  intro t h0
  rcases le_total t T with l | l
  · exact (mx (show t ∈ Icc 0 T from ⟨h0,l⟩)).trans (le_max_left _ _)
  · exact ((split T ht t l).trans (add_le_add_right (h t l).le _)).trans (le_max_right _ _)
