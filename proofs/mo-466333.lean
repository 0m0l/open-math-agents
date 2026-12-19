import OMAStatements.S_mo_466333

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v

namespace OMA.S_mo_466333

variable {X : Scheme.{v}}

private theorem basicOpen_localEquation {I : X.IdealSheafData} {W : X.affineOpens}
    {a : Γ(X, W.1)} (ha : IsLocalEquation I W a) :
    X.basicOpen a = W.1 ⊓ complement I := by
  ext x
  constructor
  · intro hx
    have hxW := X.basicOpen_le a hx
    refine ⟨hxW, ?_⟩
    change x ∉ I.support
    rw [I.mem_support_iff_of_mem hxW, ha.1, X.zeroLocus_span, X.zeroLocus_singleton]
    exact fun h ↦ h hx
  · rintro ⟨hxW, hx⟩
    change x ∉ I.support at hx
    rw [I.mem_support_iff_of_mem hxW, ha.1, X.zeroLocus_span, X.zeroLocus_singleton] at hx
    exact not_not.mp hx

private theorem basicOpen_section {I : X.IdealSheafData} (hI : IsEffectiveCartier I)
    {n : ℕ} (hn : 0 < n) {r : Γ((complement I : Scheme), ⊤)} {V : X.Opens}
    (hs : IsSection I n r V) : (complement I).toScheme.basicOpen r = (complement I).ι ⁻¹ᵁ V := by
  let U := complement I
  apply SetLike.ext
  intro x
  obtain ⟨W, a, hxW, ha⟩ := hI (U.ι x)
  obtain ⟨t, ht, heq⟩ := hs W a ha
  have hinf (M N : X.Opens) : U.ι ⁻¹ᵁ (M ⊓ N) = (U.ι ⁻¹ᵁ M) ⊓ (U.ι ⁻¹ᵁ N) := rfl
  have hunit : U.toScheme.basicOpen (U.ι.app W.1 a) = U.ι ⁻¹ᵁ W.1 := by
    rw [← Scheme.preimage_basicOpen, basicOpen_localEquation ha, ← show U = complement I from rfl,
      hinf, U.ι_preimage_self, inf_top_eq]
  change U.ι.app W.1 t = _ at heq
  have hopen := congrArg (U.toScheme.basicOpen (U := U.ι ⁻¹ᵁ W.1)) heq
  rw [← Scheme.preimage_basicOpen, ht, hinf, Scheme.basicOpen_mul,
    Scheme.basicOpen_pow _ _ hn, hunit, Scheme.basicOpen_res] at hopen
  change x ∈ U.toScheme.basicOpen r ↔ x ∈ U.ι ⁻¹ᵁ V
  change x ∈ U.ι ⁻¹ᵁ W.1 at hxW
  exact ⟨fun hx ↦ (hopen.ge ⟨⟨hxW, hx⟩, hxW⟩).1, fun hx ↦ (hopen.le ⟨hx, hxW⟩).1.2⟩

private theorem quasiAffine_complement {I : X.IdealSheafData}
    [CompactSpace (complement I).toScheme] (hI : IsEffectiveCartier I) (hA : IsAmple I) :
    (complement I).toScheme.IsQuasiAffine := by
  let U := complement I
  apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
  intro x
  obtain ⟨V, n, r, hx, hVU, hV, hn, hs⟩ := hA U (U.ι x) x.2
  refine ⟨r, ?_, ?_⟩
  · rw [basicOpen_section hI hn hs, ← U.ι.isAffineOpen_iff_of_isOpenImmersion,
      U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hVU]
    exact hV
  · rw [basicOpen_section hI hn hs]
    exact hx

private theorem appLE_of_eq_app {Y Z : Scheme.{v}} {f g : Y ⟶ Z}
    (h : f = g) (W : Z.Opens) : f.appLE W (g ⁻¹ᵁ W) (by rw [h]) = g.app W := by
  subst g
  exact f.appLE_eq_app

/-- The pulled back section equation rules out closure points over the divisor. -/
private theorem graph_closure_avoids_support {I : X.IdealSheafData}
    (hI : IsEffectiveCartier I) (hA : IsAmple I) {P : Scheme.{v}}
    (p : P ⟶ X) (q : P ⟶ Spec Γ((complement I : Scheme), ⊤))
    (i : (complement I : Scheme) ⟶ P) (hp : i ≫ p = (complement I).ι)
    (hq : i ≫ q = (complement I).toScheme.toSpecΓ) {z : P}
    (hz : z ∈ closure (Set.range i)) : p z ∈ complement I := by
  classical
  by_contra hzU
  let U := complement I
  obtain ⟨W, a, hzW, ha⟩ := hI (p z)
  obtain ⟨V, n, r, hzV, _, _, hn, hs⟩ := hA ⊤ (p z) (by trivial)
  obtain ⟨t, ht, heq⟩ := hs W a ha
  let B := p ⁻¹ᵁ W.1
  let B' := U.ι ⁻¹ᵁ W.1
  have hB : i ⁻¹ᵁ B = B' := by
    rw [← Scheme.Hom.comp_preimage, hp]
  have hqB : B ≤ q ⁻¹ᵁ (⊤ : (Spec Γ(U.toScheme, ⊤)).Opens) := fun _ _ ↦ trivial
  let s : Γ(Spec Γ(U.toScheme, ⊤), ⊤) := (Scheme.ΓSpecIso _).inv r
  let b : Γ(P, B) := q.appLE ⊤ B hqB s * (p.app W.1 a) ^ n
  let d : Γ(P, B) := p.app W.1 t - b
  have hpull (v : Γ(X, W.1)) : i.appLE B B' hB.ge (p.app W.1 v) = U.ι.app W.1 v := by
    have h : B' ≤ (i ≫ p) ⁻¹ᵁ W.1 := by rw [hp]
    exact ConcreteCategory.congr_hom
      ((Scheme.Hom.comp_appLE i p W.1 B' h).symm.trans (appLE_of_eq_app hp W.1)) v
  have hratio : i.appLE B B' hB.ge (q.appLE ⊤ B hqB s) =
      U.toScheme.presheaf.map (homOfLE (le_top : B' ≤ ⊤)).op r := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE i q ⊤ B B' hqB hB.ge]
    have hglobal : (i ≫ q).appTop s = r := by
      rw [hq, Scheme.toSpecΓ_appTop]
      exact (ConcreteCategory.congr_hom ((Scheme.ΓSpecIso _).inv_hom_id) r)
    change U.toScheme.presheaf.map (homOfLE (le_top : B' ≤ ⊤)).op ((i ≫ q).appTop s) = _
    exact congrArg _ hglobal
  have hzero : i.appLE B B' hB.ge d = 0 := by
    change i.appLE B B' hB.ge (p.app W.1 t -
      q.appLE ⊤ B hqB s * (p.app W.1 a) ^ n) = 0
    rw [map_sub, map_mul, map_pow, hpull, hpull, hratio, sub_eq_zero]
    exact heq
  have hV : z ∈ P.basicOpen (p.app W.1 t) := by
    rw [← Scheme.preimage_basicOpen, ht]
    exact ⟨hzV, hzW⟩
  have ha0 : z ∉ P.basicOpen (p.app W.1 a) := by
    rw [← Scheme.preimage_basicOpen, basicOpen_localEquation ha]
    exact fun h ↦ hzU h.2
  have hb0 : z ∉ P.basicOpen b := by
    dsimp [b]
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hn]
    exact fun h ↦ ha0 h.2
  have hd : z ∈ P.basicOpen d := by
    have he : d + b = p.app W.1 t := sub_add_cancel _ _
    have hz' := P.basicOpen_add_le d b (show z ∈ P.basicOpen (d + b) by rwa [he])
    exact (show z ∈ P.basicOpen d ∨ z ∈ P.basicOpen b from hz').resolve_right hb0
  obtain ⟨y, hy, x, rfl⟩ := mem_closure_iff.mp hz _ (P.basicOpen d).isOpen hd
  have hone := congrArg (U.toScheme.basicOpen (U := B')) hzero
  rw [Scheme.basicOpen_appLE, Scheme.basicOpen_zero] at hone
  have hxB : x ∈ B' := hB ▸ (show x ∈ i ⁻¹ᵁ B from P.basicOpen_le d hy)
  have hmem : x ∈ B' ⊓ i ⁻¹ᵁ P.basicOpen d := ⟨hxB, hy⟩
  rw [hone] at hmem
  exact hmem

/-- Over the complement the graph is a section of a separated map, hence closed. -/
private theorem graph_isClosed {I : X.IdealSheafData}
    (hI : IsEffectiveCartier I) (hA : IsAmple I) {P : Scheme.{v}}
    (p : P ⟶ X) [IsSeparated p] (q : P ⟶ Spec Γ((complement I : Scheme), ⊤))
    (i : (complement I : Scheme) ⟶ P) (hp : i ≫ p = (complement I).ι)
    (hq : i ≫ q = (complement I).toScheme.toSpecΓ) : IsClosed (Set.range i) := by
  let U := complement I
  let j := pullback.snd U.ι p
  let p' := pullback.fst U.ι p
  let k := pullback.lift (𝟙 U.toScheme) i (by simpa using hp.symm)
  have hk : k ≫ p' = 𝟙 U.toScheme := pullback.lift_fst _ _ _
  have : IsClosedImmersion (k ≫ p') := by rw [hk]; infer_instance
  have : IsClosedImmersion k := IsClosedImmersion.of_comp k p'
  have hj : Set.range j = (↑(p ⁻¹ᵁ U) : Set P) := by
    rw [← Scheme.Hom.coe_opensRange]
    change ((pullback.snd U.ι p).opensRange : Set P) = _
    rw [Scheme.Hom.opensRange_pullbackSnd, U.opensRange_ι]
  have hki : k ≫ j = i := pullback.lift_snd _ _ _
  have hrange : Set.range i = j '' Set.range k := by
    rw [← Set.range_comp, ← hki]
    rfl
  apply isClosed_of_closure_subset
  intro z hz
  have hzU := graph_closure_avoids_support hI hA p q i hp hq hz
  have hzj : z ∈ Set.range j := hj.symm ▸ hzU
  obtain ⟨w, rfl⟩ := hzj
  rw [hrange] at hz ⊢
  have hw : w ∈ closure (Set.range k) := by
    rw [j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    exact hz
  rw [k.isClosedEmbedding.isClosed_range.closure_eq] at hw
  exact ⟨w, hw, rfl⟩

/-- The universally closed projection sends the closed graph to a closed image. -/
private theorem affine_complement {S : Scheme.{v}} [IsAffine S] (f : X ⟶ S)
    [UniversallyClosed f] {I : X.IdealSheafData} [CompactSpace (complement I).toScheme]
    (hI : IsEffectiveCartier I) (hA : IsAmple I) : IsAffine (complement I : Scheme) := by
  let U := complement I
  have : U.toScheme.IsQuasiAffine := quasiAffine_complement hI hA
  let e := U.toScheme.toSpecΓ
  let g := Spec.map (U.ι ≫ f).appTop ≫ S.isoSpec.inv
  have hcomm : U.ι ≫ f = e ≫ g := by
    calc
      U.ι ≫ f = (U.ι ≫ f) ≫ S.toSpecΓ ≫ inv S.toSpecΓ := by simp
      _ = e ≫ g := Scheme.toSpecΓ_naturality_assoc (U.ι ≫ f) (inv S.toSpecΓ)
  let p := pullback.fst f g
  let q := pullback.snd f g
  let i := pullback.lift U.ι e hcomm
  have hp : i ≫ p = U.ι := pullback.lift_fst _ _ _
  have hq : i ≫ q = e := pullback.lift_snd _ _ _
  have hclosed := graph_isClosed hI hA p q i hp hq
  have he : IsClosed (Set.range e) := by
    rw [← hq]
    change IsClosed (Set.range (q ∘ i))
    rw [Set.range_comp]
    exact q.isClosedMap _ hclosed
  have : IsClosedImmersion e := IsClosedImmersion.of_isPreimmersion e he
  exact isAffine_of_isAffineHom e

end OMA.S_mo_466333

open OMA.S_mo_466333

theorem OMA.solution : type_of% @OMA.S_mo_466333.main := by
  intro A _ _ X f hproper _ I hI hA
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : CompactSpace (complement I).toScheme :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (complement I : Set X))
  exact affine_complement f hI hA
