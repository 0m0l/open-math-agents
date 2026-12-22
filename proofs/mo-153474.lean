import OMAStatements.S_mo_153474
import Mathlib

namespace OMA.S_mo_153474

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

abbrev cocountableTopology (α : Type u) : TopologicalSpace α where
  IsOpen s := s = ∅ ∨ sᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (by simp)
    rcases ht with rfl | ht
    · exact Or.inl (by simp)
    exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S h := by
    by_cases he : ⋃₀ S = ∅
    · exact Or.inl he
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    exact Or.inr (((h s hs).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x, hxs⟩)).mono
      (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hs)))

lemma cocountable_isClosed {α : Type u} {s : Set α} (hs : s.Countable) :
    @IsClosed α (cocountableTopology α) s := by
  apply (@isOpen_compl_iff α s (cocountableTopology α)).mp
  change sᶜ = ∅ ∨ sᶜᶜ.Countable
  exact Or.inr (by simpa using hs)

lemma cocountable_compact_finite {α : Type u} {s : Set α}
    (hs : @IsCompact α (cocountableTopology α) s) : s.Finite := by
  let _ := cocountableTopology α
  by_contra h
  obtain ⟨c, hcs, hcc, hci⟩ := (show s.Infinite from h).exists_subset_countable_infinite
  have hc : IsCompact c := by
    simpa only [Set.inter_eq_right.mpr hcs] using hs.inter_right (cocountable_isClosed hcc)
  have : DiscreteTopology c := by
    apply discreteTopology_iff_forall_isClosed.mpr
    intro t
    have ht : (Subtype.val '' t : Set α).Countable :=
      hcc.mono (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      (cocountable_isClosed ht).preimage (continuous_subtype_val : Continuous ((↑) : c → α))
  have : CompactSpace c := isCompact_iff_compactSpace.mp hc
  have : Finite c := Set.finite_univ_iff.mp (isCompact_iff_finite.mp isCompact_univ)
  exact hci (Set.toFinite c)

lemma cocountable_not_open_compact {α : Type u} [Uncountable α] {s : Set α}
    (ho : @IsOpen α (cocountableTopology α) s) (hn : s.Nonempty)
    (hc : @IsCompact α (cocountableTopology α) s) : False := by
  have hu := (cocountable_compact_finite hc).countable.union
    (ho.resolve_left (Set.nonempty_iff_ne_empty.mp hn))
  exact Set.not_countable_univ (by simpa only [Set.union_compl_self] using hu)

abbrev k : CommRingCat.{u} := CommRingCat.of (ULift.{u} (ZMod 2))

lemma k_hom_unique {R : CommRingCat.{u}} (f g : k.{u} ⟶ R) : f = g := by
  apply CommRingCat.hom_ext
  have h : f.hom.comp ULift.ringEquiv.symm.toRingHom =
      g.hom.comp ULift.ringEquiv.symm.toRingHom := Subsingleton.elim _ _
  ext x
  exact DFunLike.congr_fun h x.down

noncomputable def constantFieldSheaf (B : TopCat.{u}) : B.Sheaf CommRingCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology B) CommRingCat.{u}).obj k

-- The constant presheaf has the same germ map on every neighborhood.
-- Sheafification preserves its stalk.
noncomputable def constantFieldStalkIso (B : TopCat.{u}) (x : B) :
    k.{u} ≅ TopCat.Presheaf.stalk (constantFieldSheaf B).1 x := by
  let P : B.Presheaf CommRingCat.{u} := (Functor.const _).obj k
  let D : (OpenNhds x)ᵒᵖ ⥤ CommRingCat.{u} := (OpenNhds.inclusion x).op ⋙ P
  let C : Cocone D := constCocone _ k
  let v : (colimit D) ⟶ k := colimit.desc D C
  have hv (U : (OpenNhds x)ᵒᵖ) : colimit.ι D U ≫ v = 𝟙 k := colimit.ι_desc C U
  let t : (OpenNhds x)ᵒᵖ := op ⊤
  have ht (U : (OpenNhds x)ᵒᵖ) : colimit.ι D U = colimit.ι D t := by
    let i : t ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
    simpa [D, P] using colimit.w D i
  let e : k.{u} ≅ P.stalk x :=
    { hom := colimit.ι D t
      inv := v
      hom_inv_id := hv t
      inv_hom_id := by
        apply colimit.hom_ext
        intro U
        change colimit.ι D U ≫ (v ≫ colimit.ι D t) = colimit.ι D U ≫ 𝟙 _
        rw [← Category.assoc, hv]
        change 𝟙 (D.obj t) ≫ colimit.ι D t = _
        rw [Category.id_comp, Category.comp_id]
        exact (ht U).symm }
  let m := (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map
    (toSheafify (Opens.grothendieckTopology B) P)
  letI hm : IsIso m := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P
  exact e ≪≫ @asIso _ _ _ _ m hm

noncomputable def constantFieldSpace (B : TopCat.{u}) : LocallyRingedSpace.{u} where
  carrier := B
  presheaf := (constantFieldSheaf B).1
  IsSheaf := (constantFieldSheaf B).2
  isLocalRing x := (constantFieldStalkIso B x).commRingCatIsoToRingEquiv.isLocalRing

noncomputable def constants (B : TopCat.{u}) :
    k.{u} ⟶ LocallyRingedSpace.Γ.obj (op (constantFieldSpace B)) :=
  (toSheafify (Opens.grothendieckTopology B) ((Functor.const _).obj k)).app (op ⊤)

-- Adjunction reduces a sheaf map to a ring map on global sections.
noncomputable def constantFieldHomEquiv {T : LocallyRingedSpace.{u}} {B : TopCat.{u}}
    (a : T.toTopCat ⟶ B) :
    (constantFieldSheaf B ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} a).obj T.𝒪) ≃
      (k.{u} ⟶ LocallyRingedSpace.Γ.obj (op T)) :=
  (constantSheafAdj (Opens.grothendieckTopology B) CommRingCat.{u}
    (isTerminalTop (α := Opens B))).homEquiv _ _

noncomputable def toConstantFieldSpace {T : LocallyRingedSpace.{u}} {B : TopCat.{u}}
    (a : T.toTopCat ⟶ B) (r : k.{u} ⟶ LocallyRingedSpace.Γ.obj (op T)) :
    T ⟶ constantFieldSpace B := by
  let f : T.toPresheafedSpace ⟶ (constantFieldSpace B).toPresheafedSpace :=
    ⟨a, ((constantFieldHomEquiv a).symm r).hom⟩
  refine ⟨f, fun x ↦ ⟨fun b hb ↦ ?_⟩⟩
  let e : k.{u} ≃+* (constantFieldSpace B).presheaf.stalk (f.base x) :=
    (constantFieldStalkIso B (a x)).commRingCatIsoToRingEquiv
  have hn : b ≠ 0 := by
    intro h
    subst b
    exact (not_isUnit_zero (M₀ := T.presheaf.stalk x)) (by simpa only [map_zero] using hb)
  have hk : e.symm b ≠ 0 := by
    intro hb'
    apply hn
    simpa only [hb', map_zero] using (e.apply_symm_apply b).symm
  have hu : IsUnit (e (e.symm b)) := (isUnit_iff_ne_zero.mpr hk).map e.toRingHom
  exact Eq.mp (congrArg IsUnit (e.apply_symm_apply b)) hu

lemma constantFieldSpace_hom_ext {T : LocallyRingedSpace.{u}} {B : TopCat.{u}}
    {f g : T ⟶ constantFieldSpace B} (h : f.base = g.base) : f = g := by
  change LocallyRingedSpace.Hom T (constantFieldSpace B) at f g
  cases f with | mk f hf =>
  cases g with | mk g hg =>
  change PresheafedSpace.Hom T.toPresheafedSpace (constantFieldSpace B).toPresheafedSpace at f g
  cases f with | mk a c =>
  cases g with | mk a' c' =>
  change a = a' at h
  subst a'
  have hc : (⟨c⟩ : constantFieldSheaf B ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} a).obj T.𝒪) = ⟨c'⟩ :=
    (constantFieldHomEquiv a).injective (k_hom_unique _ _)
  cases congrArg (fun m => m.hom) hc
  rfl

lemma globalGerm_isIso_of_subsingleton {B : TopCat.{u}} [Subsingleton B]
    (P : B.Presheaf CommRingCat.{u}) (x : B) : IsIso (P.Γgerm x) := by
  let t : (OpenNhds x)ᵒᵖ := op ⊤
  have hU (y : OpenNhds x) : y = ⊤ := by
    apply Subtype.ext
    change y.1 = (⊤ : Opens B)
    apply top_unique
    intro z _
    exact Subsingleton.elim x z ▸ y.2
  have ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun y ↦ eqToHom (congrArg op (hU y.unop))) (fun _ _ ↦ Subsingleton.elim _ _)
  exact (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ P)).isIso_ι_app_of_isTerminal t ht

noncomputable def fieldPoint (B : TopCat.{u}) (b : B) :
    (Spec k.{u}).toLocallyRingedSpace ⟶ constantFieldSpace B :=
  toConstantFieldSpace (TopCat.ofHom ⟨fun _ ↦ b, continuous_const⟩) (Scheme.ΓSpecIso k).inv

lemma fieldPoint_openImmersion (B : TopCat.{u}) [DiscreteTopology B] (b : B) :
    LocallyRingedSpace.IsOpenImmersion (fieldPoint B b) := by
  let S := (Spec k.{u}).toLocallyRingedSpace
  have : Subsingleton (S.toTopCat : Type u) := inferInstanceAs (Subsingleton (PrimeSpectrum k.{u}))
  have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum k.{u}))
  have (x : S) : IsIso ((fieldPoint B b).stalkMap x) := by
    let e := constantFieldStalkIso B ((fieldPoint B b).base x)
    have hg : IsIso (S.presheaf.Γgerm x) := globalGerm_isIso_of_subsingleton S.presheaf x
    let d : k.{u} ≅ S.presheaf.stalk x :=
      (Scheme.ΓSpecIso k).symm ≪≫ @asIso _ _ _ _ (S.presheaf.Γgerm x) hg
    have he : e.hom ≫ (fieldPoint B b).stalkMap x = d.hom := k_hom_unique _ _
    have : IsIso (e.hom ≫ (fieldPoint B b).stalkMap x) := he.symm ▸ inferInstanceAs (IsIso d.hom)
    exact IsIso.of_isIso_comp_left e.hom _
  apply LocallyRingedSpace.IsOpenImmersion.of_stalk_iso
  change IsOpenEmbedding (fun _ : S ↦ b)
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨continuous_const, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ isOpen_discrete _⟩

noncomputable def discreteFieldScheme (B : TopCat.{u}) [DiscreteTopology B] : Scheme.{u} where
  toLocallyRingedSpace := constantFieldSpace B
  local_affine b := by
    let f := fieldPoint B b
    have : LocallyRingedSpace.IsOpenImmersion f := fieldPoint_openImmersion B b
    have hOpen : IsOpen ({b} : Set B) := isOpen_discrete _
    -- Both open immersions have the same singleton image.
    let U : OpenNhds b := ⟨⟨{b}, hOpen⟩, Set.mem_singleton b⟩
    let i := (constantFieldSpace B).ofRestrict U.isOpenEmbedding
    have hi : LocallyRingedSpace.IsOpenImmersion i := inferInstance
    have hr : Set.range f.base = Set.range i.base := by
      have h₁ : Set.range f.base = ({b} : Set B) := by
        have : Nonempty ((Spec k.{u}).toLocallyRingedSpace : Type u) :=
          inferInstanceAs (Nonempty (PrimeSpectrum k.{u}))
        exact Set.range_const
      exact h₁.trans Subtype.range_coe_subtype.symm
    let p := LocallyRingedSpace.IsOpenImmersion.lift f i hr.ge
    let q := LocallyRingedSpace.IsOpenImmersion.lift i f hr.le
    refine ⟨U, k, ⟨⟨p, q, ?_, ?_⟩⟩⟩
    · change p ≫ q = 𝟙 _
      apply (cancel_mono i).mp
      simp only [p, q, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]
    · change q ≫ p = 𝟙 _
      apply (cancel_mono f).mp
      simp only [p, q, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]

structure CoarsePoint : Type u where
  val : ULift.{u} ℝ

structure DiscretePoint : Type u where
  val : ULift.{u} ℝ

instance : TopologicalSpace CoarsePoint.{u} := cocountableTopology CoarsePoint

instance : TopologicalSpace DiscretePoint.{u} := ⊥

instance : DiscreteTopology DiscretePoint.{u} := ⟨rfl⟩

instance : Uncountable CoarsePoint.{u} :=
  (show Function.Injective (CoarsePoint.mk : ULift.{u} ℝ → CoarsePoint.{u}) from
    fun _ _ h ↦ congrArg CoarsePoint.val h).uncountable

def discreteCopy : CoarsePoint.{u} ≃ DiscretePoint.{u} where
  toFun a := ⟨a.val⟩
  invFun b := ⟨b.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev coarseBase : TopCat.{u} := TopCat.of CoarsePoint

abbrev discreteBase : TopCat.{u} := TopCat.of DiscretePoint

noncomputable def comparison : (discreteFieldScheme discreteBase.{u}).toLocallyRingedSpace ⟶
    constantFieldSpace coarseBase.{u} :=
  toConstantFieldSpace (TopCat.ofHom ⟨discreteCopy.symm, continuous_of_discreteTopology⟩)
    (constants discreteBase)

lemma comparison_bijective {T : LocallyRingedSpace.{u}} [CompactSpace T.toTopCat] :
    Function.Bijective (fun f : T ⟶ (discreteFieldScheme discreteBase.{u}).toLocallyRingedSpace ↦
      f ≫ comparison) := by
  constructor
  · intro f g h
    apply constantFieldSpace_hom_ext
    ext x
    have hx := congrArg (fun m : T ⟶ constantFieldSpace coarseBase.{u} ↦ m.base x) h
    exact discreteCopy.symm.injective hx
  · intro f
    let b : T.toTopCat → CoarsePoint.{u} := f.base
    have hb : Continuous b := f.base.hom.continuous
    have hfin : (Set.range b).Finite := cocountable_compact_finite (isCompact_range hb)
    -- Intersecting with the finite image makes every subset pull back to a closed set.
    have hc : Continuous (discreteCopy ∘ b) := by
      apply continuous_iff_isClosed.mpr
      intro s _
      change IsClosed (b ⁻¹' (discreteCopy ⁻¹' s))
      let c := Set.range b ∩ (discreteCopy ⁻¹' s)
      have hs : c.Countable := (hfin.subset Set.inter_subset_left).countable
      have he : b ⁻¹' c = b ⁻¹' (discreteCopy ⁻¹' s) := by
        ext x
        change (b x ∈ Set.range b ∧ discreteCopy (b x) ∈ s) ↔ discreteCopy (b x) ∈ s
        simp
      exact he ▸ (cocountable_isClosed hs).preimage hb
    let a : T.toTopCat ⟶ discreteBase.{u} := TopCat.ofHom ⟨discreteCopy ∘ b, hc⟩
    let f' := toConstantFieldSpace a (constants coarseBase ≫ LocallyRingedSpace.Γ.map f.op)
    refine ⟨f', constantFieldSpace_hom_ext ?_⟩
    ext x
    exact discreteCopy.symm_apply_apply (b x)

lemma coarse_not_scheme (Z : Scheme.{u}) :
    ¬ Nonempty (constantFieldSpace coarseBase.{u} ≅ Z.toLocallyRingedSpace) := by
  rintro ⟨e⟩
  let W := constantFieldSpace coarseBase.{u}
  let x : W := ⟨ULift.up 0⟩
  let y : Z := e.hom.base x
  obtain ⟨U, R, ⟨i⟩⟩ := Z.local_affine y
  let F := LocallyRingedSpace.forgetToTop
  let eTop : CoarsePoint.{u} ≃ₜ Z := TopCat.homeoOfIso (F.mapIso e)
  let V : Set Z := U.1.1
  let iTop : V ≃ₜ PrimeSpectrum R := TopCat.homeoOfIso (F.mapIso i)
  have : CompactSpace V := iTop.symm.surjective.compactSpace iTop.symm.continuous
  let f : V → CoarsePoint.{u} := eTop.symm ∘ Subtype.val
  have hf : IsOpenEmbedding f := eTop.symm.isOpenEmbedding.comp U.isOpenEmbedding
  apply cocountable_not_open_compact (s := Set.range f)
  · exact hf.isOpen_range
  · exact Set.range_nonempty_iff_nonempty.mpr ⟨⟨y, U.2⟩⟩
  · exact isCompact_range hf.continuous

lemma affinePoints_comparison_iso :
    Nonempty (affinePoints.obj (constantFieldSpace coarseBase.{u}) ≅
      affinePoints.obj ((Scheme.forgetToLocallyRingedSpace).obj
        (discreteFieldScheme discreteBase.{u}))) := by
  let η := affinePoints.map comparison.{u}
  have (A : AffineScheme.{u}ᵒᵖ) : IsIso (η.app A) := by
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    let S := AffineScheme.forgetToScheme.obj A.unop
    have hS : IsAffine S := isAffine_affineScheme A.unop
    have hT : CompactSpace S.toLocallyRingedSpace.toTopCat := Scheme.compactSpace_of_isAffine S
    exact comparison_bijective (T := S.toLocallyRingedSpace)
  have : IsIso η := NatIso.isIso_of_isIso_app η
  exact ⟨(asIso η).symm⟩

lemma affinePoints_not_essSurj : ¬ affinePoints.{u}.EssSurj := by
  intro h
  let P := (Functor.const (AffineScheme.{u}ᵒᵖ)).obj (PEmpty.{u + 1} : Type u)
  obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage P
  let A : AffineScheme.{u} := AffineScheme.of (∅ : Scheme.{u})
  have hx : PEmpty.{u + 1} := e.hom.app (op A) (LocallyRingedSpace.emptyTo X)
  exact hx.elim

end OMA.S_mo_153474

theorem OMA.solution : type_of% @OMA.S_mo_153474.main := by
  refine ⟨⟨_, _, OMA.S_mo_153474.coarse_not_scheme, OMA.S_mo_153474.affinePoints_comparison_iso⟩,
    OMA.S_mo_153474.affinePoints_not_essSurj⟩
