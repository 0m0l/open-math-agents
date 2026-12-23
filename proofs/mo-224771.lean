import OMAStatements.S_mo_224771

open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace Set Filter
open OMA.S_mo_224771

namespace OMA.P_mo_224771

/-- A proper separated local homeomorphism with finite fibers is a covering map. -/
lemma covering_of_proper {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {f : E → B} (surj : Function.Surjective f) (proper : IsProperMap f)
    (sep : IsSeparatedMap f) (fin : ∀ b : B, (f ⁻¹' {b}).Finite)
    (localHomeomorph : IsLocalHomeomorph f) : IsCoveringMap f := by
  classical
  intro b
  let I := f ⁻¹' {b}
  have : Finite I := fin b
  obtain ⟨x, hx⟩ := surj b
  have : Nonempty I := ⟨⟨x, hx⟩⟩
  have : Nonempty E := ⟨x⟩
  have : DiscreteTopology I :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun x _ ↦
      (localHomeomorph x).imp fun _ h ↦ ⟨h.1, h.2.symm⟩).1
  have disjointNhds : I.PairwiseDisjoint (𝓝 : E → Filter E) := fun x hx y hy ↦
    isSeparatedMap_iff_disjoint_nhds.mp sep x y (hx.trans hy.symm)
  obtain ⟨D, hD, disj⟩ := disjointNhds.exists_mem_filter_basis (fin b) nhds_basis_opens
  choose φ hφ using fun x : I ↦ localHomeomorph x.val
  let S (i : I) : Set E := D i ∩ (φ i).source
  have hS (i : I) : IsOpen (S i) := (hD i).2.inter (φ i).open_source
  have memS (i : I) : (i : E) ∈ S i := ⟨(hD i).1, (hφ i).1⟩
  have coverNhds : ⋃ i, S i ∈ nhdsSet I :=
    (isOpen_iUnion hS).mem_nhdsSet.2 fun x hx ↦ mem_iUnion_of_mem ⟨x, hx⟩ (memS ⟨x, hx⟩)
  obtain ⟨W, hW, hWS⟩ := isClosedMap_iff_comap_nhds_le.mp proper.isClosedMap coverNhds
  obtain ⟨V, hVW, hV, hbV⟩ := mem_nhds_iff.mp hW
  let U := V ∩ ⋂ i, f '' S i
  have hU : IsOpen U := hV.inter <|
    isOpen_iInter_of_finite fun i ↦ localHomeomorph.isOpenMap _ (hS i)
  have hsurj (i : I) : (S i).SurjOn f U := inter_subset_right.trans (iInter_subset _ i)
  have hinj (i : I) : (S i).InjOn f := (hφ i).2 ▸ (φ i).injOn.mono inter_subset_right
  have hopen (i : I) {W' : Set B} (hWU : W' ⊆ U) :
      IsOpen W' ↔ IsOpen (f ⁻¹' W' ∩ S i) := by
    refine ⟨fun h ↦ (h.preimage proper.continuous).inter (hS i), fun h ↦ ?_⟩
    have := localHomeomorph.isOpenMap _ h
    rwa [image_preimage_inter, inter_eq_left.2 (hWU.trans (hsurj i))] at this
  refine IsEvenlyCovered.of_trivialization
    (t := hU.trivializationDiscrete S U (fun i _ h ↦ hopen i h) hinj hsurj
      (pairwise_disjoint_mono disj.subtype fun _ ↦ inter_subset_left)
      ((preimage_mono (inter_subset_left.trans hVW)).trans hWS)) ?_
  exact ⟨hbV, mem_iInter.mpr fun i ↦ ⟨i, memS i, i.2⟩⟩

lemma proper_of_covering {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {f : E → B} (cov : IsCoveringMap f) (fin : ∀ b : B, (f ⁻¹' {b}).Finite) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨cov.continuous, ?_, fun b ↦ (fin b).isCompact⟩
  choose _ U hbU hU _ H hH using cov
  have cover : IsOpenCover fun b ↦ (⟨U b, hU b⟩ : Opens B) :=
    top_unique fun b _ ↦ Opens.mem_iSup.2 ⟨b, hbU b⟩
  refine cover.isClosedMap_iff_restrictPreimage.2 fun b ↦ ?_
  have := (fin b).to_subtype
  convert (isProperMap_fst_of_compactSpace.comp (H b).isProperMap).isClosedMap
  exact funext fun z ↦ Subtype.ext (hH b z).symm


abbrev CR := CommRingCat.{0}

abbrev push {S T : TopCat.{0}} (f : S ⟶ T) := TopCat.Presheaf.pushforward CR f

noncomputable abbrev adj {S T : TopCat.{0}} (f : S ⟶ T) :=
  TopCat.Presheaf.pullbackPushforwardAdjunction CR f

noncomputable abbrev inverseImage {S T : TopCat.{0}} (f : S ⟶ T) (F : T.Presheaf CR) :=
  (TopCat.Presheaf.pullback CR f).obj F

noncomputable abbrev liftedSheaf {S T : TopCat.{0}} (f : S ⟶ T) (F : T.Presheaf CR) :=
  (presheafToSheaf (Opens.grothendieckTopology S) CR).obj (inverseImage f F)

noncomputable abbrev sheafUnit {S T : TopCat.{0}} (f : S ⟶ T) (F : T.Presheaf CR) :=
  toSheafify (Opens.grothendieckTopology S) (inverseImage f F)

noncomputable def presheafLift {X : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : T ⟶ X.toTopCat) : PresheafedSpace CR :=
  ⟨T, (liftedSheaf f X.presheaf).obj⟩

noncomputable def projection {X : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : T ⟶ X.toTopCat) : presheafLift f ⟶ X.toPresheafedSpace :=
  ⟨f, (adj f).homEquiv _ _ (sheafUnit f X.presheaf)⟩

open TopCat.Presheaf in
lemma stalkMap_factor {P : PresheafedSpace CR} {X : LocallyRingedSpace.{0}}
    (p : P ⟶ X.toPresheafedSpace)
    {m : inverseImage p.base X.presheaf ⟶ P.presheaf}
    (hm : (adj p.base).homEquiv _ _ m = p.c) (x : P) :
    p.stalkMap x = stalkPullbackHom CR p.base X.presheaf x ≫ (stalkFunctor CR x).map m := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  erw [germ_stalkPullbackHom_assoc, PresheafedSpace.stalkMap_germ, stalkFunctor_map_germ]
  rw [← hm, Adjunction.homEquiv_unit]
  rfl

lemma projection_stalk_iso {X : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : T ⟶ X.toTopCat) (x : T) : IsIso ((projection f).stalkMap x) := by
  rw [stalkMap_factor (projection f) (m := sheafUnit f X.presheaf) rfl x]
  exact IsIso.comp_isIso'
    (TopCat.Presheaf.stalkPullbackIso CR f X.presheaf x).isIso_hom
    (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CR (inverseImage f X.presheaf))

noncomputable def liftedSpace {X : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : T ⟶ X.toTopCat) : LocallyRingedSpace.{0} where
  toPresheafedSpace := presheafLift f
  IsSheaf := (liftedSheaf f X.presheaf).property
  isLocalRing x :=
    (@asIso _ _ _ _ ((projection f).stalkMap x) (projection_stalk_iso f x))
      |>.commRingCatIsoToRingEquiv.isLocalRing

noncomputable def liftedProjection {X : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : T ⟶ X.toTopCat) : liftedSpace f ⟶ X where
  toHom := projection f
  prop x := @isLocalHom_of_isIso _ _ ((projection f).stalkMap x) (projection_stalk_iso f x)

noncomputable def comparison {Z X : LocallyRingedSpace.{0}} (q : Z ⟶ X) :
    liftedSheaf q.base X.presheaf ⟶ Z.𝒪 :=
  ⟨sheafifyLift (Opens.grothendieckTopology Z.toTopCat)
    ((adj q.base).homEquiv _ _ |>.symm q.c) Z.IsSheaf⟩

lemma comparison_comp {Z X : LocallyRingedSpace.{0}} (q : Z ⟶ X) :
    sheafUnit q.base X.presheaf ≫ (comparison q).hom =
      ((adj q.base).homEquiv _ _).symm q.c := by
  apply toSheafify_sheafifyLift

lemma comparison_iso {Z X : LocallyRingedSpace.{0}} (q : Z ⟶ X)
    (hq : ∀ z : Z, IsIso (q.stalkMap z)) : IsIso (comparison q) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (comparison q)).mpr
  intro z
  let K := TopCat.Presheaf.stalkFunctor CR z
  let l := TopCat.Presheaf.stalkPullbackHom CR q.base X.presheaf z ≫
    K.map (sheafUnit q.base X.presheaf)
  have hl : IsIso l := IsIso.comp_isIso'
    (TopCat.Presheaf.stalkPullbackIso CR q.base X.presheaf z).isIso_hom
    (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z CR _)
  have eq : l ≫ K.map (comparison q).hom = q.stalkMap z := by
    dsimp only [l]
    erw [Category.assoc, ← K.map_comp, comparison_comp]
    exact (stalkMap_factor q.toHom
      (((adj q.base).homEquiv _ _).apply_symm_apply q.c) z).symm
  change IsIso (K.map (comparison q).hom)
  have : IsIso (l ≫ K.map (comparison q).hom) := eq ▸ hq z
  exact IsIso.of_isIso_comp_left l _

lemma section_lift {Y Z X : LocallyRingedSpace.{0}} (q : Z ⟶ X)
    (hq : ∀ z : Z, IsIso (q.stalkMap z)) (h : Y.toTopCat ⟶ Z.toTopCat)
    (d : X.presheaf ⟶ (push q.base).obj ((push h).obj Y.presheaf)) :
    ∃! c : Z.presheaf ⟶ (push h).obj Y.presheaf, q.c ≫ (push q.base).map c = d := by
  let J := Opens.grothendieckTopology Z.toTopCat
  have := comparison_iso q hq
  let G : TopCat.Sheaf CR Z.toTopCat :=
    ⟨(push h).obj Y.presheaf, TopCat.Sheaf.pushforward_sheaf_of_sheaf h Y.IsSheaf⟩
  let e := ((fullyFaithfulSheafToPresheaf J CR).homEquiv (X := Z.sheaf) (Y := G)).symm.trans <|
    ((asIso (comparison q)).symm.homCongr (Iso.refl _)).trans <|
    ((sheafificationAdjunction J CR).homEquiv _ _).trans ((adj q.base).homEquiv _ _)
  have he (c : Z.presheaf ⟶ G.obj) : e c = q.c ≫ (push q.base).map c := by
    change (adj q.base).homEquiv _ _ (sheafUnit q.base X.presheaf ≫ ((comparison q).hom ≫ c) ≫ 𝟙 _) = _
    erw [Category.comp_id, ← Category.assoc, comparison_comp,
      Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    rfl
  simp only [← he]
  exact e.bijective.existsUnique d

lemma lift_hom {Y Z X : LocallyRingedSpace.{0}} (p : Y ⟶ X) (q : Z ⟶ X)
    (hq : ∀ z : Z, IsIso (q.stalkMap z)) (h : Y.toTopCat ⟶ Z.toTopCat)
    (hh : h ≫ q.base = p.base) :
    ∃! g : Y ⟶ Z, g.base = h ∧ g ≫ q = p := by
  rcases p with ⟨⟨pbase, pc⟩, hp⟩
  change h ≫ q.base = pbase at hh
  subst pbase
  obtain ⟨c, hc, unique⟩ := section_lift q hq h pc
  let g₀ : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace := ⟨h, c⟩
  have hc₀ : g₀ ≫ q.toHom = ⟨h ≫ q.base, pc⟩ := by
    rw [← hc]
    rfl
  have localG (y : Y) : IsLocalHom (g₀.stalkMap y).hom := by
    have : IsIso (q.toHom.stalkMap (g₀.base y)) := hq _
    have : IsLocalHom ((⟨h ≫ q.base, pc⟩ : PresheafedSpace.Hom
        Y.toPresheafedSpace X.toPresheafedSpace).stalkMap y).hom := hp y
    rw [(IsIso.eq_inv_comp _).2 ((PresheafedSpace.stalkMap.comp g₀ q.toHom y).symm.trans
      (PresheafedSpace.stalkMap.congr_hom _ _ hc₀ y))]
    simp only [CommRingCat.hom_comp]
    repeat' apply +allowSynthFailures RingHom.isLocalHom_comp
    all_goals first | exact this | apply isLocalHom_of_isIso
  let g : Y ⟶ Z := ⟨g₀, localG⟩
  refine ⟨g, ⟨rfl, LocallyRingedSpace.Hom.ext' hc₀⟩, ?_⟩
  rintro ⟨⟨gbase, gc⟩, glocal⟩ ⟨hgbase, hgcomp⟩
  change gbase = h at hgbase
  subst gbase
  apply LocallyRingedSpace.Hom.ext'
  change (⟨h, gc⟩ : PresheafedSpace.Hom _ _) = ⟨h, c⟩
  congr 1
  apply unique
  have eq := congrArg LocallyRingedSpace.Hom.toHom hgcomp
  change (⟨h ≫ q.base, q.c ≫ (push q.base).map gc⟩ : PresheafedSpace.Hom _ _) =
    ⟨h ≫ q.base, pc⟩ at eq
  injection eq

end OMA.P_mo_224771

open OMA.P_mo_224771 in
theorem OMA.solution : type_of% @OMA.S_mo_224771.main := by
  intro X _ _
  refine ⟨?_, ?_, ?_⟩
  · intro Y p hp
    exact ⟨hp.1, covering_of_proper hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1,
      hp.2.2.2.1⟩
  · intro T f hf
    refine ⟨liftedSpace f, liftedProjection f, Iso.refl T, ?_, Category.id_comp f⟩
    exact ⟨hf.1, proper_of_covering hf.2.1 hf.2.2, hf.2.1.isSeparatedMap, hf.2.2,
      hf.2.1.isLocalHomeomorph, projection_stalk_iso f⟩
  · intro Y Z p q _ hq h hh
    exact lift_hom p q hq.2.2.2.2.2 h hh
