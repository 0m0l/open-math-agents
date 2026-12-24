import OMAStatements.S_mo_82890

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_82890.main := by
  intro X G E _ _ _ _ _ _ _ c hc
  constructor
  · intro h x
    choose g hg using h x
    let f := fun t : E => t + c x x
    have hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0 :=
      (hasStrictFDerivAt_id (𝕜 := ℝ) (x := (0 : E))).add_const _
    have ht : ∀ᶠ t in 𝓝 0, f t ∈ (c x).target :=
      hf.continuousAt.eventually ((c x).open_target.eventually_mem
        (by simpa [f] using (c x).map_source (hc x)))
    refine ⟨fun t => g ((c x).symm (f t)), _, ?_, ?_, hf.congr_of_eventuallyEq ?_, ?_⟩
    · simp [hg, f, (c x).left_inv (hc x)]
    · exact ht.mono fun t h' => by rw [hg]; exact (c x).map_target h'
    · exact ht.mono fun t h' => by simp only [hg, (c x).right_inv h']
    · exact LinearMap.range_eq_top.mpr (fun y => ⟨y, rfl⟩)
  · intro h x y
    let R := fun a b : X => ∃ g : G, g • a = b
    have loc (a : X) : ∀ᶠ b in 𝓝 a, R a b := by
      obtain ⟨g, D, e, ht, hd, hs⟩ := h a
      have hm := hd.map_nhds_eq_of_surj hs
      simp only [e] at hm
      have he : ∀ᶠ z in 𝓝 (c a a), R a ((c a).symm z) := by
        rw [← hm, eventually_map]
        exact ht.mono fun t ht' => ⟨g t, ((c a).left_inv ht').symm⟩
      filter_upwards [(c a).open_source.eventually_mem (hc a),
        ((c a).continuousAt (hc a)).eventually he] with b hb hb'
      rwa [(c a).left_inv hb] at hb'
    have cl : IsClopen {b | R x b} := by
      constructor
      swap
      · apply isOpen_iff_mem_nhds.mpr
        rintro a ⟨u, rfl⟩
        filter_upwards [loc (u • x)] with b hb
        obtain ⟨v, rfl⟩ := hb
        exact ⟨v * u, mul_smul _ _ _⟩
      · apply isOpen_compl_iff.mp
        apply isOpen_iff_mem_nhds.mpr
        intro a ha
        filter_upwards [loc a] with b hb
        obtain ⟨v, rfl⟩ := hb
        rintro ⟨u, hu⟩
        exact ha ⟨v⁻¹ * u, by rw [mul_smul, hu, inv_smul_smul]⟩
    exact show y ∈ {b | R x b} from by
      rw [cl.eq_univ ⟨x, 1, one_smul _ _⟩]
      exact mem_univ _
