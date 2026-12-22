import OMAStatements.S_mo_472495

open Topology Set Filter

private lemma orbit_smul_mem_nhds
    {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [TopologicalSpace V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
    (x : V) [LocallyCompactSpace (MulAction.orbit G x)]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    (fun g : G => (⟨g • x, MulAction.mem_orbit x g⟩ : MulAction.orbit G x)) '' U ∈
      𝓝 (⟨x, MulAction.mem_orbit_self x⟩ : MulAction.orbit G x) := by
  have : Nonempty (MulAction.orbit G x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  -- Find a compact neighborhood K of 1 with K⁻¹ * K ⊆ U
  have hmul : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
    continuous_inv.comp continuous_fst |>.mul continuous_snd
  have h1 : (fun p : G × G => p.1⁻¹ * p.2) (1, 1) = 1 := by simp
  have hnhds : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1, 1) : G × G) := by
    apply hmul.continuousAt.preimage_mem_nhds
    simpa [h1] using hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨V₁, hV₁, V₂, hV₂, hVsub⟩
  have hV : V₁ ∩ V₂ ∈ 𝓝 (1 : G) := Filter.inter_mem hV₁ hV₂
  rcases exists_compact_mem_nhds (1 : G) with ⟨K₀, _, hK₀n⟩
  rcases exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV hK₀n)) with
    ⟨K, hKc, hKn, hKsub⟩
  have hKsubV : K ⊆ V₁ ∩ V₂ := hKsub.trans (interior_subset.trans inter_subset_left)
  have hKK : ∀ a ∈ K, ∀ b ∈ K, a⁻¹ * b ∈ U := fun a ha b hb =>
    hVsub (Set.mk_mem_prod (hKsubV ha).1 (hKsubV hb).2)
  -- Cover G by countably many translates of K
  have hcover : ∃ S : Set G, S.Countable ∧ ⋃ g ∈ S, (g • ·) '' K = Set.univ := by
    have hstep : ∀ n : ℕ, ∃ F : Finset G, compactCovering G n ⊆ ⋃ g ∈ F, (g • ·) '' K := by
      intro n
      have hcov : compactCovering G n ⊆ ⋃ g : G, (g • ·) '' interior K := by
        intro y _
        rw [Set.mem_iUnion]
        exact ⟨y, 1, hKn, by simp⟩
      have hopen : ∀ g : G, IsOpen ((g • ·) '' interior K) := fun g =>
        (Homeomorph.mulLeft g).isOpenMap _ isOpen_interior
      rcases (isCompact_compactCovering G n).elim_finite_subcover _ hopen hcov with ⟨F, hF⟩
      refine ⟨F, hF.trans ?_⟩
      gcongr with g _
      exact interior_subset
    choose F hF using hstep
    refine ⟨⋃ n : ℕ, (F n : Set G), Set.countable_iUnion (fun n => (F n).countable_toSet), ?_⟩
    ext y
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    have hy : y ∈ ⋃ n : ℕ, compactCovering G n := by
      rw [iUnion_compactCovering]
      exact Set.mem_univ y
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨n, hn⟩
    have := hF n hn
    rw [Set.mem_iUnion₂] at this
    rcases this with ⟨g, hg, hy'⟩
    exact ⟨g, ⟨n, hg⟩, hy'⟩
  rcases hcover with ⟨S, hSc, hSuniv⟩
  -- Push forward to orbit G x
  let φ : G → MulAction.orbit G x := fun g => ⟨g • x, MulAction.mem_orbit x g⟩
  have hφ_cont : Continuous φ :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hOrb_cov : (⋃ g ∈ S, φ '' ((g • ·) '' K)) = Set.univ := by
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    rcases hy with ⟨g, rfl⟩
    have hg : g ∈ ⋃ s ∈ S, (s • ·) '' K := by rw [hSuniv]; exact Set.mem_univ g
    rw [Set.mem_iUnion₂] at hg
    rcases hg with ⟨s, hs, k, hk, rfl⟩
    exact ⟨s, hs, s • k, ⟨k, hk, rfl⟩, rfl⟩
  -- Use BaireSpace on orbit G x
  have hclosed : ∀ g ∈ S, IsClosed (φ '' ((g • ·) '' K)) := fun g _ =>
    ((hKc.image (continuous_const_mul g)).image hφ_cont).isClosed
  have hnonempty : ∃ g ∈ S, (interior (φ '' ((g • ·) '' K))).Nonempty := by
    by_contra h
    push Not at h
    have hdense : Dense (⋂ g ∈ S, (φ '' ((g • ·) '' K))ᶜ) := by
      apply dense_biInter_of_isOpen
      · intro g hg
        exact (hclosed g hg).isOpen_compl
      · exact hSc
      · intro g hg
        rw [dense_iff_closure_eq, closure_compl, h g hg, compl_empty]
    have hempty : (⋂ g ∈ S, (φ '' ((g • ·) '' K))ᶜ) = ∅ := by
      rw [← Set.compl_iUnion₂, hOrb_cov, Set.compl_univ]
    rw [hempty, dense_iff_closure_eq, closure_empty] at hdense
    exact Set.empty_ne_univ (α := MulAction.orbit G x) hdense
  rcases hnonempty with ⟨g, _, ⟨y, hy⟩⟩
  have hy_mem : y ∈ φ '' ((g • ·) '' K) := interior_subset hy
  rcases hy_mem with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  -- Left multiplication by (g * k)⁻¹ on orbit G x is a homeomorphism
  let L : MulAction.orbit G x ≃ₜ MulAction.orbit G x :=
    { toFun := fun z => ⟨(g * k)⁻¹ • z.1, by
        rcases z.2 with ⟨h, hh⟩
        exact ⟨(g * k)⁻¹ * h, by simp [mul_smul, hh]⟩⟩
      invFun := fun z => ⟨(g * k) • z.1, by
        rcases z.2 with ⟨h, hh⟩
        exact ⟨(g * k) * h, by simp [mul_smul, hh]⟩⟩
      left_inv := fun z => by ext; simp [← mul_smul]
      right_inv := fun z => by ext; simp [← mul_smul]
      continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk (fun z => by
        rcases z.2 with ⟨h, hh⟩
        exact ⟨(g * k)⁻¹ * h, by simp [mul_smul, hh]⟩)
      continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk (fun z => by
        rcases z.2 with ⟨h, hh⟩
        exact ⟨(g * k) * h, by simp [mul_smul, hh]⟩) }
  have hLx : L (φ (g • k)) = ⟨x, MulAction.mem_orbit_self x⟩ := by
    apply Subtype.ext
    change (g * k)⁻¹ • (g * k) • x = x
    rw [← mul_smul, inv_mul_cancel, one_smul]
  have hopen : IsOpen (L '' interior (φ '' ((g • ·) '' K))) :=
    L.isOpenMap _ isOpen_interior
  have hx_mem : (⟨x, MulAction.mem_orbit_self x⟩ : MulAction.orbit G x) ∈
      L '' interior (φ '' ((g • ·) '' K)) := by
    rw [← hLx]
    exact Set.mem_image_of_mem L hy
  apply Filter.mem_of_superset (hopen.mem_nhds hx_mem)
  rintro z ⟨w, hw, rfl⟩
  rcases interior_subset hw with ⟨_, ⟨k', hk', rfl⟩, rfl⟩
  refine ⟨k⁻¹ * k', hKK k hk k' hk', Subtype.ext ?_⟩
  change (k⁻¹ * k') • x = (g * k)⁻¹ • (g * k') • x
  rw [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem OMA.solution : type_of% @OMA.S_mo_472495.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ x _
  let e := (MulAction.orbitEquivQuotientStabilizer G x).symm
  have hcont : Continuous e := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact (continuous_id.smul continuous_const).subtype_mk _
  have hopen : IsOpenMap e := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨q, hqW, rfl⟩
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    have hpre : IsOpen ((QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x) ⁻¹' W) :=
      hW.preimage QuotientGroup.continuous_mk
    have hg_mem : g ∈ (QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x) ⁻¹' W := hqW
    let U : Set G := (g⁻¹ • ·) '' ((QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x) ⁻¹' W)
    have hU : U ∈ 𝓝 (1 : G) := by
      have hUopen : IsOpen U := (Homeomorph.mulLeft g⁻¹).isOpenMap _ hpre
      exact hUopen.mem_nhds ⟨g, hg_mem, by simp⟩
    have hnhds := orbit_smul_mem_nhds x hU
    let Lg : MulAction.orbit G x ≃ₜ MulAction.orbit G x :=
      { toFun := fun z => ⟨g • z.1, by
          rcases z.2 with ⟨h, hh⟩
          exact ⟨g * h, by simp [mul_smul, hh]⟩⟩
        invFun := fun z => ⟨g⁻¹ • z.1, by
          rcases z.2 with ⟨h, hh⟩
          exact ⟨g⁻¹ * h, by simp [mul_smul, hh]⟩⟩
        left_inv := fun z => by ext; simp [← mul_smul]
        right_inv := fun z => by ext; simp [← mul_smul]
        continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk (fun z => by
          rcases z.2 with ⟨h, hh⟩
          exact ⟨g * h, by simp [mul_smul, hh]⟩)
        continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk (fun z => by
          rcases z.2 with ⟨h, hh⟩
          exact ⟨g⁻¹ * h, by simp [mul_smul, hh]⟩) }
    have hLg_nhds : Lg '' ((fun u : G => (⟨u • x, MulAction.mem_orbit x u⟩ : MulAction.orbit G x)) '' U) ∈
        𝓝 (Lg ⟨x, MulAction.mem_orbit_self x⟩) :=
      Lg.isOpenMap.image_mem_nhds hnhds
    have hLgx : Lg ⟨x, MulAction.mem_orbit_self x⟩ = e (QuotientGroup.mk g) := by
      ext
      simp [Lg, e]
    rw [hLgx] at hLg_nhds
    apply Filter.mem_of_superset hLg_nhds
    rintro z ⟨_, ⟨u, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨QuotientGroup.mk w, hw, Subtype.ext ?_⟩
    change w • x = g • (g⁻¹ * w) • x
    rw [← mul_smul, mul_inv_cancel_left]
  let hH : G ⧸ MulAction.stabilizer G x ≃ₜ MulAction.orbit G x :=
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        have : e.invFun ⁻¹' W = e '' W := by
          ext z
          change e.symm z ∈ W ↔ z ∈ e '' W
          simp
        rw [this]
        exact hopen W hW }
  exact hH.isHomeomorph
