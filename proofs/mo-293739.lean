import OMAStatements.S_mo_293739
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_293739.main := by
  intro Λ Y D _ _ _ _ _ _ hΛ f hopen hsurj
  have hop := hopen hsurj
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨y₀, -⟩ := hsurj ((0 : ℂ ⧸ Λ), d)
  have cov : IsCoveringMap (QuotientAddGroup.mk (s := Λ)) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm Λ hΛ).isCoveringMap
  let g : C(Y, ℂ ⧸ Λ) := ContinuousMap.fst.comp f
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g y₀)
  obtain ⟨G, ⟨-, hGl⟩, -⟩ := cov.existsUnique_continuousMap_lifts g y₀ e₀ he₀
  have hGopen : IsOpenMap G := by
    rw [isOpenMap_iff_nhds_le]
    intro y
    obtain ⟨e, he, hpe⟩ := cov.isLocalHomeomorph (G y)
    have h1 : nhds (G y) = Filter.map e.symm (nhds (e (G y))) := by
      rw [e.symm.map_nhds_eq (e.map_source he), e.left_inv he]
    have h2 : e (G y) = g y := by
      rw [← hpe]
      exact congrFun hGl y
    have h3 : nhds (g y) ≤ Filter.map g (nhds y) := (isOpenMap_iff_nhds_le.mp hop) y
    have h4 : (e.symm ∘ g) =ᶠ[nhds y] G := by
      have : ∀ᶠ y' in nhds y, G y' ∈ e.source :=
        G.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)
      filter_upwards [this] with y' hy'
      show e.symm (g y') = G y'
      rw [← congrFun hGl y', hpe]
      exact e.left_inv hy'
    calc nhds (G y) = Filter.map e.symm (nhds (g y)) := by rw [h1, h2]
      _ ≤ Filter.map e.symm (Filter.map g (nhds y)) := Filter.map_mono h3
      _ = Filter.map (e.symm ∘ g) (nhds y) := Filter.map_map
      _ = Filter.map G (nhds y) := Filter.map_congr h4
  have hrange_cpt := isCompact_range G.continuous
  have hclopen : IsClopen (Set.range G) := ⟨hrange_cpt.isClosed, hGopen.isOpen_range⟩
  have huniv := hclopen.eq_univ ⟨G y₀, Set.mem_range_self y₀⟩
  rw [huniv] at hrange_cpt
  exact noncompact_univ ℂ hrange_cpt
