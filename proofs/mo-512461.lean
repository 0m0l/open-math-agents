import OMAStatements.S_mo_512461

open OMA.S_mo_512461 Polynomial Set Filter Finset

private theorem criticalTest (p : ℝ[X]) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) ↔
    (0 ≤ p.eval 0 ∧ 0 ≤ p.leadingCoeff) ∧ badCriticalPoints p = ∅ := by
  classical
  by_cases hdeg : p.natDegree = 0
  · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hdeg
    simp only [eval_C, leadingCoeff_C, badCriticalPoints, derivative_C, roots_zero, Multiset.toFinset_zero, filter_empty, and_true, and_self]
    exact ⟨fun h => h 0 le_rfl, fun h _ _ => h⟩
  have hd : 0 < p.degree := by
    rw [degree_eq_natDegree (fun h => hdeg (by simp [h]))]
    exact_mod_cast Nat.pos_of_ne_zero hdeg
  constructor
  · intro h
    refine ⟨⟨h 0 le_rfl, ?_⟩, ?_⟩
    · by_contra! hc
      obtain ⟨x,hx,hneg⟩ := ((eventually_ge_atTop 0).and
        ((p.tendsto_atBot_of_leadingCoeff_nonpos hd hc.le).eventually_lt_atBot 0)).exists
      exact (h x hx).not_gt hneg
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_, hp, hneg⟩ := mem_filter.mp hx
      exact (h x hp.le).not_gt hneg
  · rintro ⟨⟨_,hl⟩,he⟩ x hx
    by_contra! hneg
    obtain ⟨b,hb,hpos⟩ := ((eventually_gt_atTop x).and
      ((p.tendsto_atTop_of_leadingCoeff_nonneg hd hl).eventually_gt_atTop 0)).exists
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (hx.trans hb.le))
      p.continuous.continuousOn
    have hzneg := (hm ⟨hx,hb.le⟩).trans_lt hneg
    have hleft : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
    have hright : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
    have hmin := hm.isLocalMin (Icc_mem_nhds hleft hright)
    have hroot := hmin.hasDerivAt_eq_zero (p.hasDerivAt z)
    have hmem : z ∈ badCriticalPoints p := by
      refine mem_filter.mpr ⟨?_, hleft, hzneg⟩
      exact Multiset.mem_toFinset.mpr ((mem_roots (derivative_ne_zero.mpr hdeg)).mpr hroot)
    simpa [he] using hmem

theorem OMA.solution : type_of% @OMA.S_mo_512461.main := by
  classical
  intro n
  have hs : {p | p ∈ family n ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x} =
      ((endpointCandidates n).filter (badCriticalPoints · = ∅) : Set ℝ[X]) := by
    ext p
    simp only [Set.mem_setOf_eq, Finset.mem_coe, endpointCandidates, mem_filter,
      criticalTest, and_assoc]
  rw [hs, Set.ncard_coe_finset, card_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : badCriticalPoints p = ∅
  · simp [h]
  · simp [h, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))]

