import OMAStatements.S_mo_325425

open OMA.S_mo_325425
open Set Filter Topology

namespace OMA.P_mo_325425

lemma open_nd_empty {X : Type*} [TopologicalSpace X] {s : Set X}
    (ho : IsOpen s) (hn : IsNowhereDense s) : s = ∅ := by
  apply eq_empty_of_subset_empty
  have h := ho.subset_interior_closure
  rwa [show interior (closure s) = ∅ from hn] at h

lemma rat_meagre : IsMeagre (range (fun q : ℚ => (q : ℝ))) := by
  have he : range (fun q : ℚ => (q : ℝ)) = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
    ext x
    simp [eq_comm]
  rw [he]
  apply isMeagre_iUnion
  intro q
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, closure_singleton, interior_singleton]

lemma regular_neighborhood {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) :
    ∃ V : Set X, x ∈ V ∧ V ⊆ s ∧ interior (closure V) = V := by
  obtain ⟨C, hC, hc, hsub⟩ := exists_mem_nhds_isClosed_subset (hs.mem_nhds hx)
  refine ⟨interior C, mem_interior_iff_mem_nhds.mpr hC, interior_subset.trans hsub, ?_⟩
  exact (interior_mono hc.closure_interior_subset).antisymm
    isOpen_interior.subset_interior_closure

lemma borel_approx {V : Set ℝ} (hVm : MeasurableSet V) :
    ∃ U : Set ℝ, IsOpen U ∧ IsMeagre (V \ U) ∧ IsMeagre (U \ V) := by
  obtain ⟨U, hUo, hEq⟩ := hVm.residualEq_isOpen
  refine ⟨U, hUo, ?_, ?_⟩
  · change (V \ U)ᶜ ∈ residual ℝ
    filter_upwards [hEq.mem_iff] with x hx
    simp only [mem_compl_iff, Set.mem_sdiff]
    exact fun h => h.2 (hx.mp h.1)
  · change (U \ V)ᶜ ∈ residual ℝ
    filter_upwards [hEq.mem_iff] with x hx
    simp only [mem_compl_iff, Set.mem_sdiff]
    exact fun h => h.2 (hx.mpr h.1)

lemma rat_meets {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ range (fun q : ℚ => (q : ℝ)), x ∈ U := by
  have hd : Dense (range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  exact hd.exists_mem_open ho hne

end OMA.P_mo_325425

open OMA.P_mo_325425

theorem OMA.solution : type_of% @OMA.S_mo_325425.main := by
  intro h
  obtain ⟨T, ht, _, _, hf, hb, hc, hm⟩ := h
  let Q : Set ℝ := range (fun q : ℚ => (q : ℝ))
  have hQm : @IsMeagre ℝ usualTopology Q := rat_meagre
  have hQn : @IsNowhereDense ℝ T Q := (hm Q).mpr hQm
  have hQc : @IsClosed ℝ T Q := hc Q hQn
  obtain ⟨V, hVne, hVsub, hVreg⟩ :
      ∃ V : Set ℝ, V.Nonempty ∧ V ⊆ Qᶜ ∧ @interior ℝ T (@closure ℝ T V) = V := by
    letI : TopologicalSpace ℝ := T
    letI : T35Space ℝ := ht
    have hQuniv : Q ≠ univ := by
      intro he
      have hn := hQn
      rw [he, IsNowhereDense, closure_univ, interior_univ] at hn
      exact univ_nonempty.ne_empty hn
    obtain ⟨x, hx⟩ : Qᶜ.Nonempty := by
      by_contra hno
      apply hQuniv
      have he : Qᶜ = ∅ := not_nonempty_iff_eq_empty.mp hno
      simpa using congrArg (fun s : Set ℝ => sᶜ) he
    obtain ⟨V, hxV, hV, hreg⟩ := regular_neighborhood hQc.isOpen_compl hx
    exact ⟨V, ⟨x, hxV⟩, hV, hreg⟩
  have hVo : @IsOpen ℝ T V := hVreg ▸ @isOpen_interior ℝ T (@closure ℝ T V)
  have hVm : MeasurableSet V := hb V hVreg
  obtain ⟨U, hUo, hVU, hUV⟩ := borel_approx hVm
  have hUne : U.Nonempty := by
    by_contra hno
    have he : U = ∅ := not_nonempty_iff_eq_empty.mp hno
    have hn : @IsNowhereDense ℝ T V := by
      apply (hm V).mpr
      rw [he, sdiff_empty] at hVU
      exact hVU
    exact hVne.ne_empty (@open_nd_empty ℝ T V hVo hn)
  have hUVsub : U ⊆ V := by
    letI : TopologicalSpace ℝ := T
    have hu : IsOpen U := hf U hUo
    have hn : IsNowhereDense (U \ V) := (hm _).mpr hUV
    have hn' : IsNowhereDense (U \ closure V) := by
      refine IsNowhereDense.mono (s := U \ V) ?_ hn
      intro x hx
      exact ⟨hx.1, fun h => hx.2 (subset_closure h)⟩
    have he : U \ closure V = ∅ := open_nd_empty (hu.sdiff isClosed_closure) hn'
    have hs : U ⊆ closure V := by
      intro x hx
      by_contra hh
      have hm' : x ∈ U \ closure V := ⟨hx, hh⟩
      rw [he] at hm'
      exact hm'
    rw [← hVreg]
    exact interior_maximal hs hu
  obtain ⟨x, hxQ, hxU⟩ := rat_meets hUo hUne
  exact (hVsub (hUVsub hxU)) hxQ
