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
  have finiteI : Finite I := fin b
  have nonemptyI : Nonempty I := by
    obtain ⟨x, hx⟩ := surj b
    exact ⟨⟨x, hx⟩⟩
  have nonemptyE : Nonempty E := ⟨(Classical.arbitrary I : E)⟩
  have nonemptyFun : Nonempty (B → E) := ⟨fun _ ↦ Classical.arbitrary E⟩
  have discreteI : DiscreteTopology I :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun x _ ↦
      (localHomeomorph x).imp fun _ h ↦ ⟨h.1, h.2.symm⟩).1
  have disjointNhds : I.PairwiseDisjoint (𝓝 : E → Filter E) := by
    intro x hx y hy hxy
    exact isSeparatedMap_iff_disjoint_nhds.mp sep x y
      ((show f x = b from hx).trans (show f y = b from hy).symm) hxy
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
  have hUi (i : I) : U ⊆ f '' S i := inter_subset_right.trans (iInter_subset _ i)
  have hsurj (i : I) : (S i).SurjOn f U :=
    (surjOn_image f _).mono subset_rfl (hUi i)
  have hinj (i : I) : (S i).InjOn f := by
    rw [(hφ i).2]
    exact (φ i).injOn.mono inter_subset_right
  have hopen (i : I) {W' : Set B} (hWU : W' ⊆ U) :
      IsOpen W' ↔ IsOpen (f ⁻¹' W' ∩ S i) := by
    refine ⟨fun h ↦ (h.preimage proper.continuous).inter (hS i), fun h ↦ ?_⟩
    have eq : f '' (f ⁻¹' W' ∩ S i) = W' := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.1
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hsurj i (hWU hy)
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    rw [← eq]
    exact localHomeomorph.isOpenMap _ h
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
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro b hb
  let I := f ⁻¹' {b}
  have : Finite I := fin b
  obtain ⟨inst, U, hbU, hU, _, H, hH⟩ := cov b
  let branch (i : I) (u : U) : E := (H.symm (u, i) : E)
  have cont (i : I) : Continuous (branch i) :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  let V : Set U := ⋂ i, branch i ⁻¹' Cᶜ
  have hV : IsOpen V :=
    isOpen_iInter_of_finite fun i ↦ hC.isOpen_compl.preimage (cont i)
  have hproj (u : U) (i : I) : f (branch i u) = u := by
    simpa [branch] using (hH (H.symm (u, i))).symm
  apply mem_nhds_iff.mpr
  refine ⟨Subtype.val '' V, ?_, hU.isOpenMap_subtype_val _ hV, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨x, hxC, hxu⟩
    let z : f ⁻¹' U := ⟨x, by change f x ∈ U; rw [hxu]; exact u.2⟩
    have hz : (H z).1 = u := Subtype.ext ((hH z).trans hxu)
    have eq : (u, (H z).2) = H z := Prod.ext hz.symm rfl
    have hc := mem_iInter.mp hu (H z).2
    change branch (H z).2 u ∉ C at hc
    apply hc
    simpa [branch, eq, z] using hxC
  · refine ⟨⟨b, hbU⟩, mem_iInter.mpr fun i ↦ ?_, rfl⟩
    exact fun hi ↦ hb ⟨_, hi, hproj _ _⟩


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
  refine Limits.colimit.hom_ext fun i ↦ ?_
  rcases i with ⟨⟨U, hx⟩⟩
  change X.presheaf.germ U (p.base x) hx ≫ p.stalkMap x =
    X.presheaf.germ U (p.base x) hx ≫
      (stalkPullbackHom CR p.base X.presheaf x ≫ (stalkFunctor CR x).map m)
  have hApp := congrArg (fun t ↦ t.app (op U)) hm
  rw [Adjunction.homEquiv_unit, NatTrans.comp_app, pushforward_map_app'] at hApp
  erw [PresheafedSpace.stalkMap_germ, ← Category.assoc,
    germ_stalkPullbackHom CR p.base X.presheaf x U hx, Category.assoc,
    stalkFunctor_map_germ, ← Category.assoc]
  exact congrArg (fun t ↦ t ≫ P.presheaf.germ ((Opens.map p.base).obj U) x hx) hApp.symm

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
  let L := @asIso _ _ _ _ l hl
  have eq : L.hom ≫ K.map (comparison q).hom = q.stalkMap z := by
    change l ≫ K.map (comparison q).hom = _
    dsimp only [l]
    erw [Category.assoc, ← K.map_comp, comparison_comp]
    exact (stalkMap_factor q.toHom
      (((adj q.base).homEquiv _ _).apply_symm_apply q.c) z).symm
  change IsIso (K.map (comparison q).hom)
  rw [L.eq_inv_comp.mpr eq]
  exact IsIso.comp_isIso' L.isIso_inv (hq z)

lemma section_lift {Y Z X : LocallyRingedSpace.{0}} (q : Z ⟶ X)
    (hq : ∀ z : Z, IsIso (q.stalkMap z)) (h : Y.toTopCat ⟶ Z.toTopCat)
    (d : X.presheaf ⟶ (push q.base).obj ((push h).obj Y.presheaf)) :
    ∃! c : Z.presheaf ⟶ (push h).obj Y.presheaf, q.c ≫ (push q.base).map c = d := by
  let J := Opens.grothendieckTopology Z.toTopCat
  have hG : ((push h).obj Y.presheaf).IsSheaf :=
    TopCat.Sheaf.pushforward_sheaf_of_sheaf h Y.IsSheaf
  let ψ := sheafifyLift J (((adj q.base).homEquiv _ _).symm d) hG
  let k := (sheafToPresheaf J CR).mapIso (@asIso _ _ _ _ (comparison q) (comparison_iso q hq))
  have hk (c : Z.presheaf ⟶ (push h).obj Y.presheaf) :
      q.c ≫ (push q.base).map c = d ↔ k.hom ≫ c = ψ := by
    rw [← ((adj q.base).homEquiv _ _).symm.injective.eq_iff,
      Adjunction.homEquiv_naturality_right_symm]
    change ((adj q.base).homEquiv _ _).symm q.c ≫ c = _ ↔ _
    erw [← comparison_comp q, Category.assoc]
    constructor
    · intro eq
      exact sheafifyLift_unique J _ hG _ eq
    · intro eq
      change (comparison q).hom ≫ c = ψ at eq
      exact (congrArg (fun t ↦ sheafUnit q.base X.presheaf ≫ t) eq).trans
        (toSheafify_sheafifyLift J _ hG)
  refine ⟨k.inv ≫ ψ, (hk _).2 (k.hom_inv_id_assoc ψ), fun c hc ↦ ?_⟩
  exact k.eq_inv_comp.mpr ((hk c).1 hc)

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
    change (⟨h ≫ q.base, q.c ≫ (push q.base).map c⟩ : PresheafedSpace.Hom _ _) = _
    exact congrArg (fun t ↦ (⟨h ≫ q.base, t⟩ : PresheafedSpace.Hom
      Y.toPresheafedSpace X.toPresheafedSpace)) hc
  have localG (y : Y) : IsLocalHom (g₀.stalkMap y).hom := by
    let e := @asIso _ _ _ _ (q.stalkMap (h y)) (hq (h y))
    refine ⟨fun a ha ↦ ?_⟩
    let b := e.inv a
    have hba : q.stalkMap (h y) b = a := by
      change (e.inv ≫ e.hom) a = a
      rw [e.inv_hom_id]
      rfl
    have eq₀ := congrArg
      (fun t : X.presheaf ⟶ (push (h ≫ q.base)).obj Y.presheaf ↦
        show X.presheaf.stalk (q.base (h y)) ⟶ Y.presheaf.stalk y from
          (⟨h ≫ q.base, t⟩ : PresheafedSpace.Hom
            Y.toPresheafedSpace X.toPresheafedSpace).stalkMap y) hc
    have eq := congrArg (fun t : X.presheaf.stalk (q.base (h y)) ⟶ Y.presheaf.stalk y ↦ t b)
      (eq₀.symm.trans (PresheafedSpace.stalkMap.comp g₀ q.toHom y))
    change _ = g₀.stalkMap y (q.stalkMap (h y) b) at eq
    rw [hba] at eq
    have hu := (hp y).map_nonunit b (eq ▸ ha)
    have hu' : IsUnit (q.stalkMap (h y) b) := hu.map (q.stalkMap (h y)).hom
    rwa [hba] at hu'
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
