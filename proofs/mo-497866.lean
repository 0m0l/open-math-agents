import OMAStatements.S_mo_497866

/-
Crux: For every RCLike field 𝕜, topological space M, and family E : M → Type
of additive commutative groups and 𝕜-modules, suppose Total E has a topology
and E is a topological vector bundle. Write q for its projective projection.
For every p : ProjectiveBundle 𝕜 E there exist an open U ⊆ M, a proof hp that
q p ∈ U, and a continuous s : U → ProjectiveBundle 𝕜 E such that
∀ b : U, q (s b) = b.val, and s ⟨q p, hp⟩ = p.

This is the local-section argument from
https://mathoverflow.net/posts/comments/1296660, with the section chosen
through the given projective point.
-/

open OMA.S_mo_497866

private theorem projective_localSection {𝕜 M : Type*} [RCLike 𝕜] [TopologicalSpace M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (Total E)] (hE : IsTopologicalVectorBundle 𝕜 E)
    (p : ProjectiveBundle 𝕜 E) :
    ∃ (U : Set M) (hp : projectiveProjection p ∈ U) (s : U → ProjectiveBundle 𝕜 E),
      IsOpen U ∧ Continuous s ∧ (∀ b, projectiveProjection (s b) = b.val) ∧
        s ⟨projectiveProjection p, hp⟩ = p := by
  rcases p with ⟨a, ℓ⟩
  obtain ⟨n, e, ha, he⟩ := hE a
  let z : Total E := ⟨a, ℓ.rep⟩
  let c : Fin n → 𝕜 := (e z).2
  have hz : z ∈ e.source := e.mem_source.mpr ha
  have hc : c ≠ 0 := by
    intro h
    have hz0 : (⟨a, 0⟩ : Total E) ∈ e.source := e.mem_source.mpr ha
    have heq : e z = e ⟨a, 0⟩ := Prod.ext
      ((e.coe_fst hz).trans (e.coe_fst hz0).symm) (h.trans (he a ha).map_zero.symm)
    exact ℓ.rep_nonzero (Bundle.TotalSpace.mk_inj.mp
      (e.toOpenPartialHomeomorph.injOn hz hz0 heq))
  let t : e.baseSet → Total E := fun b => e.toOpenPartialHomeomorph.symm (b.val, c)
  have ht : Continuous t := e.continuousOn_symm_prodMk_left.domRestrict
  have htproj (b : e.baseSet) : (t b).proj = b.val := e.proj_symm_apply' b.property
  have htne (b : e.baseSet) : (t b).snd ≠ 0 := by
    intro h
    have heq : e (t b) = (b.val, c) := e.apply_symm_apply' b.property
    have hc' : (e (t b)).2 = c := by rw [heq]
    have hmem : (t b).proj ∈ e.baseSet := htproj b ▸ b.property
    have hzero : t b = ⟨(t b).proj, 0⟩ := Bundle.TotalSpace.mk_inj.mpr h
    rw [hzero] at hc'
    exact hc (hc'.symm.trans (he _ hmem).map_zero)
  let s : e.baseSet → ProjectiveBundle 𝕜 E := fun b => projectivize 𝕜 E ⟨t b, htne b⟩
  have hproj : Continuous (projectivize 𝕜 E) := continuous_coinduced_rng
  refine ⟨e.baseSet, ha, s, e.open_baseSet, hproj.comp (ht.subtype_mk htne), htproj, ?_⟩
  have hcenter : (⟨t ⟨a, ha⟩, htne ⟨a, ha⟩⟩ : {v : Total E // v.snd ≠ 0}) =
      ⟨z, ℓ.rep_nonzero⟩ := Subtype.ext (e.symm_apply_mk_proj hz)
  change projectivize 𝕜 E ⟨t ⟨a, ha⟩, htne ⟨a, ha⟩⟩ = ⟨a, ℓ⟩
  rw [hcenter]
  change (⟨a, Projectivization.mk 𝕜 ℓ.rep ℓ.rep_nonzero⟩ : ProjectiveBundle 𝕜 E) = ⟨a, ℓ⟩
  rw [Projectivization.mk_rep]

private theorem pullbackLift_isOpenMap {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]
    (q : B → M) (V : M → Type*) [TopologicalSpace (Total V)]
    (hproj : Continuous (Bundle.TotalSpace.proj : Total V → M))
    (hsec : ∀ p : B, ∃ (U : Set M) (hp : q p ∈ U) (s : U → B),
      IsOpen U ∧ Continuous s ∧ (∀ b, q (s b) = b.val) ∧ s ⟨q p, hp⟩ = p) :
    IsOpenMap (Bundle.Pullback.lift (F := Unit) (E := V) q) := by
  intro A hA
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, hp, s, hU, hs, hsection, hcenter⟩ := hsec z.proj
  let W := (Bundle.TotalSpace.proj : Total V → M) ⁻¹' U
  have hW : IsOpen W := hU.preimage hproj
  let base : W → U := fun w => ⟨w.val.proj, w.property⟩
  have hbase : Continuous base := (hproj.comp continuous_subtype_val).subtype_mk _
  let liftSection : W → Total (Bundle.Pullback q V) := fun w =>
    ⟨s (base w), cast (congrArg V (hsection (base w)).symm) w.val.snd⟩
  have hlift (w : W) : Bundle.Pullback.lift q (liftSection w) = w.val :=
    Bundle.TotalSpace.mk_cast (hsection (base w)).symm w.val.snd
  have hcont : Continuous liftSection := by
    apply (inducing_pullbackTotalSpaceEmbedding Unit V q).continuous_iff.mpr
    change Continuous (fun w : W => (s (base w), Bundle.Pullback.lift q (liftSection w)))
    simp only [hlift]
    exact (hs.comp hbase).prodMk continuous_subtype_val
  let w₀ : W := ⟨Bundle.Pullback.lift q z, hp⟩
  have hlift_center : liftSection w₀ = z :=
    Bundle.TotalSpace.mk_cast (E := Bundle.Pullback q V) hcenter.symm z.snd
  refine ⟨Subtype.val '' (liftSection ⁻¹' A), ?_,
    hW.isOpenMap_subtype_val _ (hA.preimage hcont), ⟨w₀, ?_, rfl⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨liftSection w, hw, hlift w⟩
  · change liftSection w₀ ∈ A
    rwa [hlift_center]

theorem OMA.solution : type_of% @OMA.S_mo_497866.main := by
  intro 𝕜 M _ _ _ _ E X Y _ _ _ _ _ _ _ _ _ hE _ hY hEpos f hf hpb
  let q := projectiveProjection (𝕜 := 𝕜) (E := E)
  have hq : Function.Surjective q := by
    intro a
    letI := hEpos a
    obtain ⟨v, hv⟩ := exists_ne (0 : E a)
    exact ⟨⟨a, Projectivization.mk 𝕜 v hv⟩, rfl⟩
  let liftX := Bundle.Pullback.lift (F := Unit) (E := X) q
  let liftY := Bundle.Pullback.lift (F := Unit) (E := Y) q
  have hLiftX : Function.Surjective liftX := by
    rintro ⟨a, v⟩
    obtain ⟨p, rfl⟩ := hq a
    exact ⟨⟨p, v⟩, rfl⟩
  have hprojY : Continuous (Bundle.TotalSpace.proj : Total Y → M) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨_, e, hz, _⟩ := hY z.proj
    exact e.continuousAt_proj (e.mem_source.mpr hz)
  have hLiftY : IsOpenMap liftY := pullbackLift_isOpenMap q Y hprojY (projective_localSection hE)
  refine ⟨hf, ?_, ⟨?_, ?_⟩⟩
  · intro U hU
    have hopen : IsOpen (liftY '' (pullbackTotalMap q f '' (liftX ⁻¹' U))) :=
      hLiftY _ (hpb.isOpenMap _ (hU.preimage (Pullback.continuous_lift Unit X q)))
    rw [Set.image_image] at hopen
    change IsOpen ((fun z => totalMap f (liftX z)) '' (liftX ⁻¹' U)) at hopen
    rwa [← Set.image_image (totalMap f) liftX, hLiftX.image_preimage] at hopen
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hab : a = b := congrArg Bundle.TotalSpace.proj h
    subst b
    obtain ⟨p, rfl⟩ := hq a
    have hpull : pullbackTotalMap q f (⟨p, x⟩ : Total (Bundle.Pullback q X)) =
        pullbackTotalMap q f ⟨p, y⟩ :=
      Bundle.TotalSpace.mk_inj.mpr (Bundle.TotalSpace.mk_inj.mp h)
    exact congrArg liftX (hpb.injective hpull)
  · rintro ⟨a, v⟩
    obtain ⟨p, rfl⟩ := hq a
    obtain ⟨w, hw⟩ := hpb.surjective (⟨p, v⟩ : Total (Bundle.Pullback q Y))
    exact ⟨liftX w, congrArg liftY hw⟩
