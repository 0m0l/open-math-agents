import OMAStatements.S_mo_156626

open CategoryTheory OMA.S_mo_156626

universe u

namespace OMA.S_mo_156626

private abbrev groupHom {b : Bool} {G H : ScopedGroup.{u} b}
    (f : G.obj →* H.obj) : G ⟶ H :=
  ObjectProperty.homMk (GrpCat.ofHom f)

private theorem groupHom_ext {b : Bool} {G H : ScopedGroup.{u} b} {f g : G ⟶ H}
    (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g :=
  ObjectProperty.hom_ext (groupScope b) (GrpCat.hom_ext (MonoidHom.ext h))

private theorem finiteIndex_comap {G H : Type u} [Group G] [Group H]
    (S : Subgroup H) (hS : S.FiniteIndex) (f : G →* H) :
    (S.comap f).FiniteIndex := by
  let : S.FiniteIndex := hS
  refine ⟨?_⟩
  rw [S.index_comap f]
  exact (inferInstance : (S.subgroupOf f.range).FiniteIndex).index_ne_zero

private theorem finiteIndex_map {G H : Type u} [Group G] [Group H]
    (S : Subgroup G) (hS : S.FiniteIndex) (f : G →* H)
    (hf : Function.Injective f) (hf' : f.range.FiniteIndex) : (S.map f).FiniteIndex := by
  refine ⟨?_⟩
  rw [S.index_map_of_injective hf]
  exact Nat.mul_ne_zero hS.index_ne_zero hf'.index_ne_zero

private theorem inclusion_mem {b : Bool} (G : ScopedGroup.{u} b) (H : Subgroup G.obj)
    (h : H.FiniteIndex) :
    finiteIndexInclusions b (groupHom (G := scopedSubgroup G H h) (H := G) H.subtype) := by
  exact ⟨H.subtype_injective, by
    change H.subtype.range.FiniteIndex
    rwa [Subgroup.range_subtype]⟩

private instance multiplicativeInclusions (b : Bool) :
    (finiteIndexInclusions.{u} b).IsMultiplicative where
  id_mem G := by
    change Function.Injective (MonoidHom.id G.obj) ∧ (MonoidHom.id G.obj).range.FiniteIndex
    refine ⟨Function.injective_id, ?_⟩
    rw [(MonoidHom.id G.obj).range_eq_top_of_surjective Function.surjective_id]
    infer_instance
  comp_mem f g hf hg := by
    change Function.Injective (g.hom.hom.comp f.hom.hom) ∧
      (g.hom.hom.comp f.hom.hom).range.FiniteIndex
    refine ⟨hg.1.comp hf.1, ?_⟩
    rw [MonoidHom.range_comp]
    exact finiteIndex_map f.hom.hom.range hf.2 g.hom.hom hg.1 hg.2

private instance rightCalculusInclusions (b : Bool) :
    (finiteIndexInclusions.{u} b).HasRightCalculusOfFractions where
  exists_rightFraction {G H} φ := by
    let D := φ.s.hom.hom.range.comap φ.f.hom.hom
    have hD : D.FiniteIndex := finiteIndex_comap _ φ.hs.2 _
    let e := MonoidHom.ofInjective φ.hs.1
    let land : D →* φ.s.hom.hom.range :=
      (φ.f.hom.hom.comp D.subtype).codRestrict _ fun x => x.property
    refine ⟨{ X' := scopedSubgroup G D hD
              s := groupHom D.subtype
              hs := inclusion_mem G D hD
              f := groupHom (e.symm.toMonoidHom.comp land) }, ?_⟩
    apply groupHom_ext
    intro x
    exact (MonoidHom.apply_ofInjective_symm φ.hs.1 (land x)).symm
  ext {G H K} f g s hs h := by
    refine ⟨G, 𝟙 G, (finiteIndexInclusions b).id_mem G, ?_⟩
    rw [Category.id_comp, Category.id_comp]
    apply groupHom_ext
    intro x
    exact hs.1 (congrArg (fun k : G ⟶ K => k.hom.hom x) h)

private theorem represent {b : Bool} (G H : ScopedGroup.{u} b)
    (m : (finiteIndexInclusions b).Q.obj G ⟶ (finiteIndexInclusions b).Q.obj H) :
    ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m := by
  let W := finiteIndexInclusions.{u} b
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction W.Q W m
  let e := MonoidHom.ofInjective φ.hs.1
  let f : VirtualHom G.obj H.obj := ⟨φ.s.hom.hom.range, φ.hs.2,
    φ.f.hom.hom.comp e.symm.toMonoidHom⟩
  refine ⟨f, (MorphismProperty.RightFraction.map_eq_iff W.Q W _ _).2 ?_⟩
  refine ⟨φ.X', groupHom e.toMonoidHom, 𝟙 φ.X', ?_, ?_, ?_⟩
  · apply groupHom_ext
    intro x
    rfl
  · apply groupHom_ext
    intro x
    exact congrArg (fun y => φ.f.hom.hom y) (e.symm_apply_apply x)
  · have eq : groupHom (G := φ.X') (H := (f.fraction (G := G) (H := H)).X')
        e.toMonoidHom ≫ (f.fraction (G := G) (H := H)).s = φ.s := by
      apply groupHom_ext
      intro x
      rfl
    rw [eq]
    exact φ.hs

private theorem localize_eq_iff {b : Bool} (G H : ScopedGroup.{u} b)
    (f g : VirtualHom G.obj H.obj) :
    f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g := by
  let W := finiteIndexInclusions.{u} b
  change (f.fraction (G := G) (H := H)).map W.Q (Localization.inverts W.Q W) =
    (g.fraction (G := G) (H := H)).map W.Q (Localization.inverts W.Q W) ↔ _
  rw [MorphismProperty.RightFraction.map_eq_iff W.Q W]
  constructor
  · rintro ⟨T, t₁, t₂, hs, hf, hfin⟩
    let K := (t₁ ≫ (f.fraction (G := G) (H := H)).s).hom.hom.range
    have leF : K ≤ f.domain := by
      rintro x ⟨y, rfl⟩
      exact (t₁.hom.hom y).property
    have leG : K ≤ g.domain := by
      have eq : K = (t₂ ≫ (g.fraction (G := G) (H := H)).s).hom.hom.range := by
        change (t₁ ≫ _).hom.hom.range = _
        rw [hs]
      rw [eq]
      rintro x ⟨y, rfl⟩
      exact (t₂.hom.hom y).property
    refine ⟨K, hfin.2, leF, leG, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := x.property
    have h₁ : t₁.hom.hom y = (⟨x, leF x.property⟩ : f.domain) := Subtype.ext hy
    have h₂ : t₂.hom.hom y = (⟨x, leG x.property⟩ : g.domain) := by
      apply Subtype.ext
      exact (congrArg (fun t : T ⟶ G => t.hom.hom y) hs).symm.trans hy
    rw [← h₁, ← h₂]
    exact congrArg (fun t : T ⟶ H => t.hom.hom y) hf
  · rintro ⟨K, hK, hKF, hKG, heq⟩
    refine ⟨scopedSubgroup G K hK, groupHom (Subgroup.inclusion hKF),
      groupHom (Subgroup.inclusion hKG), ?_, ?_, ?_⟩
    · apply groupHom_ext
      intro x
      rfl
    · exact groupHom_ext heq
    · exact inclusion_mem G K hK

private theorem localize_comp {b : Bool} (G H K : ScopedGroup.{u} b)
    (f : VirtualHom G.obj H.obj) (g : VirtualHom H.obj K.obj) :
    ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
      h.localize (G := G) (H := K) =
        f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K) := by
  let W := finiteIndexInclusions.{u} b
  let P := g.domain.comap f.hom
  let D := P.map f.domain.subtype
  have hP : P.FiniteIndex := finiteIndex_comap _ g.finiteIndex _
  have hD : D.FiniteIndex := by
    refine ⟨?_⟩
    change (P.map f.domain.subtype).index ≠ 0
    rw [Subgroup.index_map_subtype P]
    exact Nat.mul_ne_zero hP.index_ne_zero f.finiteIndex.index_ne_zero
  have hmem (x : G.obj) : x ∈ D ↔ ∃ hx : x ∈ f.domain, f.hom ⟨x, hx⟩ ∈ g.domain := by
    constructor
    · rintro ⟨⟨y, hy⟩, hy', rfl⟩
      exact ⟨hy, hy'⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  let toF : D →* f.domain := D.subtype.codRestrict _ fun x => ((hmem x).1 x.property).choose
  have toG_mem (x : D) : f.hom (toF x) ∈ g.domain := ((hmem x).1 x.property).choose_spec
  let toG : D →* g.domain := (f.hom.comp toF).codRestrict _ toG_mem
  let h : VirtualHom G.obj K.obj := ⟨D, hD, g.hom.comp toG⟩
  refine ⟨h, ⟨hmem, ?_⟩, ?_⟩
  · intro x hx hy
    rfl
  let fQ := f.fraction (G := G) (H := H)
  let gQ := g.fraction (G := H) (H := K)
  let hQ := h.fraction (G := G) (H := K)
  let r : hQ.X' ⟶ fQ.X' := groupHom toF
  let s : hQ.X' ⟶ gQ.X' := groupHom toG
  have hr : r ≫ fQ.s = hQ.s := groupHom_ext (fun _ => rfl)
  have hrs : r ≫ fQ.f = s ≫ gQ.s := groupHom_ext (fun _ => rfl)
  have hs : s ≫ gQ.f = hQ.f := groupHom_ext (fun _ => rfl)
  have : IsIso (W.Q.map hQ.s) := Localization.inverts W.Q W _ hQ.hs
  let loc : W.IsInvertedBy W.Q := Localization.inverts W.Q W
  apply (cancel_epi (W.Q.map hQ.s)).mp
  change W.Q.map hQ.s ≫ hQ.map W.Q loc =
    W.Q.map hQ.s ≫ (fQ.map W.Q loc ≫ gQ.map W.Q loc)
  calc
    _ = W.Q.map hQ.f := hQ.map_s_comp_map W.Q loc
    _ = W.Q.map s ≫ W.Q.map gQ.f := by rw [← W.Q.map_comp, hs]
    _ = W.Q.map (s ≫ gQ.s) ≫ gQ.map W.Q loc := by
      rw [W.Q.map_comp, Category.assoc, gQ.map_s_comp_map]
    _ = W.Q.map r ≫ W.Q.map fQ.f ≫ gQ.map W.Q loc := by
      rw [← hrs, W.Q.map_comp, Category.assoc]
    _ = W.Q.map hQ.s ≫ (fQ.map W.Q loc ≫ gQ.map W.Q loc) := by
      rw [← fQ.map_s_comp_map W.Q loc]
      simp only [← Category.assoc, ← W.Q.map_comp, hr]

private theorem not_two_out_of_three (b : Bool) :
    ¬ (finiteIndexInclusions.{u} b).HasTwoOutOfThreeProperty := by
  let X : ScopedGroup.{u} b := ⟨GrpCat.of PUnit.{u+1}, fun _ => inferInstance⟩
  let Y : ScopedGroup.{u} b := ⟨GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))),
    fun _ => inferInstance⟩
  let f : X ⟶ Y := groupHom 1
  let g : Y ⟶ X := groupHom 1
  have hf : finiteIndexInclusions b f :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, inferInstance⟩
  have hfg : f ≫ g = 𝟙 X := groupHom_ext fun _ => Subsingleton.elim _ _
  intro h
  let := h
  have hg := (finiteIndexInclusions b).of_precomp f g hf (by
    rw [hfg]
    exact (finiteIndexInclusions b).id_mem X)
  let : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
  have : Nontrivial Y.obj := inferInstanceAs (Nontrivial (ULift (Multiplicative (ZMod 2))))
  obtain ⟨a, c, hac⟩ := exists_pair_ne Y.obj
  exact hac (hg.1 (Subsingleton.elim _ _))

end OMA.S_mo_156626

theorem OMA.solution : type_of% @OMA.S_mo_156626.main := by
  intro b
  exact ⟨inferInstance, represent, localize_eq_iff, localize_comp, not_two_out_of_three b⟩
