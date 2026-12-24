import OMAStatements.S_mo_477409
open Filter Finset
open scoped Topology

private lemma finiteCharts {H X : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (B : ℕ → H →L[ℂ] X) (escape : ∀ u : ℕ → H, Tendsto (fun i => B i (u i)) atTop (𝓝 0))
    (L : X →L[ℂ] ℂ) : ∃ N, ∀ i ≥ N, ∀ v, L (B i v) = 0 := by
  classical
  have pick (i : ℕ) : ∃ v, (∃ h, L (B i h) ≠ 0) → L (B i v) = 1 := by
    by_cases h : ∃ u, L (B i u) ≠ 0
    · obtain ⟨u, hu⟩ := h
      exact ⟨(L (B i u))⁻¹ • u, fun _ => by
        rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose v hv using pick
  have lim := (L.continuous.tendsto 0).comp (escape v)
  rw [map_zero] at lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually (eventually_ne_nhds zero_ne_one))
  refine ⟨N, fun i hi u => ?_⟩
  by_contra hu
  exact hN i hi (hv i ⟨u, hu⟩)

theorem OMA.solution : type_of% @OMA.S_mo_477409.main := by
  intro H X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ _ A B D E F G U V rebuild stable escape
    hU hV assemble evalG sepF sepG
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro z z' h
    apply sub_eq_zero.mp
    apply sepF
    intro x
    rw [map_sub, h, sub_self]
    rfl
  · intro L
    obtain ⟨N, hN⟩ := finiteCharts B escape L
    refine ⟨∑ i ∈ range N, U i (L.comp (B i)), ?_⟩
    ext x
    have lim := (L.continuous.tendsto x).comp (rebuild x)
    have ev : ∀ᶠ m in atTop, L (∑ i ∈ range m, B i (A i x)) =
        F (∑ i ∈ range N, U i (L.comp (B i))) x := by
      filter_upwards [eventually_ge_atTop N] with m hm
      simp only [map_sum, _root_.sum_apply, hU, ContinuousLinearMap.comp_apply]
      symm
      refine sum_subset (range_mono hm) ?_
      intro i _ hi
      exact hN i (le_of_not_gt (fun h => hi (mem_range.mpr h))) _
    apply tendsto_nhds_unique _ lim
    apply tendsto_const_nhds.congr'
    filter_upwards [ev] with m hm using hm.symm
  · intro w w' h
    apply sub_eq_zero.mp
    apply sepG
    intro y
    rw [map_sub, h, sub_self]
    rfl
  · intro L
    obtain ⟨w, hw⟩ := assemble (fun i => L.comp (E i))
    refine ⟨w, ?_⟩
    ext y
    have lim := ((evalG y).tendsto w).comp hw
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [stable y] with m hm
    simp only [Function.comp_apply, map_sum, _root_.sum_apply, hV, ContinuousLinearMap.comp_apply]
    rw [← map_sum, hm]
