import OMAStatements.S_mo_257153

open OMA.S_mo_257153

private theorem cover_iff_dense (s : BinString) (U : Set BinString) :
    Cover s U ↔ DenseCover s U := by
  classical
  constructor
  · intro h
    induction h with
    | mem hu =>
      intro t ht
      exact ⟨t, List.prefix_rfl, _, hu, ht⟩
    | down hst _ ih =>
      intro w hw
      exact ih w (hst.trans hw)
    | ax f _ ih =>
      intro t ht
      have htf := f.property t ht
      obtain ⟨w, hw, u, hu, huw⟩ := ih t ht _ List.prefix_rfl
      exact ⟨w, htf.trans hw, u, hu, huw⟩
  · intro h
    have extensions (t : BinString) :
        ∃ w, s <+: t → t <+: w ∧ ∃ u ∈ U, u <+: w := by
      by_cases ht : s <+: t
      · obtain ⟨w, hw⟩ := h t ht
        exact ⟨w, fun _ => hw⟩
      · exact ⟨t, fun hst => (ht hst).elim⟩
    choose f hf using extensions
    refine Cover.ax ⟨f, fun t ht => (hf t ht).1⟩ ?_
    intro t ht
    obtain ⟨u, hu, huw⟩ := (hf t ht).2
    exact Cover.down huw (Cover.mem hu)

private theorem complement_dense (P : Set BinString)
    (directed : ∀ s t, s ∈ P → t ∈ P → ∃ w ∈ P, s <+: w ∧ t <+: w) :
    DenseCover [] Pᶜ := by
  classical
  intro t _
  by_cases hfalse : t ++ [false] ∈ P
  · have htrue : t ++ [true] ∈ Pᶜ := by
      intro htrue_mem
      obtain ⟨w, _, hfalsew, htruew⟩ := directed _ _ hfalse htrue_mem
      have hlen : (t ++ [false]).length = (t ++ [true]).length := by simp
      have heq := (List.prefix_of_prefix_length_le hfalsew htruew hlen.le).eq_of_length hlen
      simp at heq
    exact ⟨t ++ [true], List.prefix_append _ _, _, htrue, List.prefix_rfl⟩
  · have hcompl : t ++ [false] ∈ Pᶜ := hfalse
    exact ⟨t ++ [false], List.prefix_append _ _, _, hcompl, List.prefix_rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  refine ⟨cover_iff_dense, ?_, ?_, ?_, ?_, ?_⟩
  · intro s U V hs hUV
    apply (cover_iff_dense s V).2
    intro t ht
    obtain ⟨w, htw, u, hu, huw⟩ := (cover_iff_dense s U).1 hs t ht
    obtain ⟨v, hwv, a, ha, hav⟩ := (cover_iff_dense u V).1 (hUV u hu) w huw
    exact ⟨v, htw.trans hwv, a, ha, hav⟩
  · intro s t U hts ht
    apply (cover_iff_dense s _).2
    intro v hsv
    obtain ⟨w, hvw, u, hu, huw⟩ := (cover_iff_dense t U).1 ht v (hts.trans hsv)
    exact ⟨w, hvw, w, ⟨u, hu, hsv.trans hvw, huw⟩, List.prefix_rfl⟩
  · intro s hs
    obtain ⟨_, _, u, hu, _⟩ := (cover_iff_dense s ∅).1 hs s List.prefix_rfl
    exact hu.elim
  · intro s _
    exact Set.mem_univ s
  · rintro ⟨P, hnil, hdirected, hmeet⟩
    have hcover := (cover_iff_dense [] Pᶜ).2 (complement_dense P hdirected)
    obtain ⟨u, hu, huc⟩ := hmeet [] Pᶜ hnil hcover
    exact huc hu
