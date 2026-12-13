import OMAStatements.S_mo_48887

-- Crux: For every topological space X : TopCat.{u} with [QuasiSober X],
-- and every F : TopCat.Sheaf (Type u) X ⥤ Type u with F.IsLeftAdjoint
-- and PreservesFiniteLimits F, there exists x : X such that for every
-- U : TopologicalSpace.Opens X, Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj U))
-- holds if and only if x ∈ U.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_48887
open scoped AlgebraicGeometry

universe u

namespace Mo48887

private abbrev OpenSheaves (X : TopCat.{u}) :=
  Sheaf (Opens.grothendieckTopology X) (Type u)

local instance opensSubcanonical (X : TopCat.{u}) : (Opens.grothendieckTopology X).Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun U V R hR s _ => by
    refine ⟨homOfLE ?_, fun W f _ => Subsingleton.elim (α := W ⟶ U) _ _,
      fun y _ => Subsingleton.elim (α := V ⟶ U) y _⟩
    intro x hx
    obtain ⟨W, f, hf, hxW⟩ := hR x hx
    exact (s f hf).le hxW

private theorem image_sSup {X : TopCat.{u}} (F : OpenSheaves X ⥤ Type u)
    [F.IsLeftAdjoint] (B : Set (Opens X)) :
    Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj (sSup B))) ↔
      ∃ U ∈ B, Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj U)) := by
  classical
  let J := Opens.grothendieckTopology X
  refine ⟨?_, ?_⟩
  · intro ⟨t⟩
    by_contra! h
    let R : Sieve (sSup B) :=
      { arrows := fun W _ => ∃ U ∈ B, W ≤ U
        downward_closed := fun ⟨U, hU, hWU⟩ g => ⟨U, hU, g.le.trans hWU⟩ }
    have hR : R ∈ J (sSup B) := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp hx
      exact ⟨U, homOfLE (le_sSup hU), ⟨U, hU, le_rfl⟩, hxU⟩
    let adj := Adjunction.ofIsLeftAdjoint F
    let a : F.obj (J.yoneda.obj (sSup B)) ⟶ ULift.{u} Bool := ↾fun _ => ⟨true⟩
    let b : F.obj (J.yoneda.obj (sSup B)) ⟶ ULift.{u} Bool := ↾fun _ => ⟨false⟩
    let P : Sheaf J (Type u) := F.rightAdjoint.obj (ULift.{u} Bool)
    have hs := (isSheaf_iff_isSheaf_of_type J _).mp P.property _ hR
    have he : J.yonedaEquiv (adj.homEquiv _ _ a) = J.yonedaEquiv (adj.homEquiv _ _ b) := by
      apply hs.isSeparatedFor.ext
      intro W f hf
      obtain ⟨U, hU, hWU⟩ := hf
      have hf' : F.map (J.yoneda.map f) ≫ a = F.map (J.yoneda.map f) ≫ b := by
        letI := h U hU
        apply ConcreteCategory.hom_ext
        intro w
        exact isEmptyElim (F.map (J.yoneda.map (homOfLE hWU)) w)
      have he' := congrArg (fun k => J.yonedaEquiv (adj.homEquiv (J.yoneda.obj W) _ k)) hf'
      simp only [adj.homEquiv_naturality_left] at he'
      exact (J.yonedaEquiv_naturality (F := P) (adj.homEquiv _ _ a) f).trans
        (he'.trans (J.yonedaEquiv_naturality (F := P) (adj.homEquiv _ _ b) f).symm)
    have hab := adj.homEquiv _ _ |>.injective (J.yonedaEquiv.injective he)
    have htf : true = false := congrArg (fun k => (k t).down) hab
    cases htf
  · rintro ⟨U, hU, ⟨t⟩⟩
    exact ⟨F.map (J.yoneda.map (homOfLE (le_sSup hU))) t⟩

private theorem image_top {X : TopCat.{u}} (F : OpenSheaves X ⥤ Type u)
    [PreservesFiniteLimits F] :
    Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj ⊤)) := by
  let G := (Opens.grothendieckTopology X).yoneda ⋙ F
  haveI : PreservesFiniteLimits G := comp_preservesFiniteLimits (Opens.grothendieckTopology X).yoneda F
  let h : IsTerminal (G.obj ⊤) := IsTerminal.isTerminalObj G ⊤ Limits.isTerminalTop
  exact ⟨(Types.isTerminalEquivUnique _ h).default⟩

private theorem image_inf {X : TopCat.{u}} (F : OpenSheaves X ⥤ Type u)
    [PreservesFiniteLimits F] (U V : Opens X) :
    Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj (U ⊓ V))) ↔
      Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj U)) ∧
      Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj V)) := by
  let G := (Opens.grothendieckTopology X).yoneda ⋙ F
  refine ⟨fun ⟨t⟩ => ⟨⟨G.map (homOfLE inf_le_left) t⟩, ⟨G.map (homOfLE inf_le_right) t⟩⟩, ?_⟩
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  haveI : PreservesFiniteLimits G := comp_preservesFiniteLimits (Opens.grothendieckTopology X).yoneda F
  have h := isLimitOfPreserves G (Preorder.isLimitBinaryFan U V)
  let c : BinaryFan (G.obj U) (G.obj V) :=
    BinaryFan.mk (P := ULift.{u} Unit) (↾fun _ => a) (↾fun _ => b)
  exact ⟨h.lift ((Cone.postcompose (pairComp U V G).inv).obj c) ⟨()⟩⟩

private theorem image_point {X : TopCat.{u}} [QuasiSober X]
    (F : OpenSheaves X ⥤ Type u) [F.IsLeftAdjoint] [PreservesFiniteLimits F] :
    ∃ x : X, ∀ U : Opens X,
      Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj U)) ↔ x ∈ U := by
  classical
  let J := Opens.grothendieckTopology X
  let A (U : Opens X) := Nonempty (F.obj (J.yoneda.obj U))
  let B : Set (Opens X) := {U | ¬ A U}
  let C : Set X := (↑(sSup B) : Set X)ᶜ
  have hbad : ¬ A (sSup B) := by
    intro h
    obtain ⟨U, hU, ht⟩ := (image_sSup F B).mp h
    exact hU ht
  have hmeet (U : Opens X) : A U ↔ (C ∩ (U : Set X)).Nonempty := by
    constructor
    · intro h
      by_contra hn
      have hle : U ≤ sSup B := by
        intro y hy
        by_contra hy'
        exact hn ⟨y, hy', hy⟩
      obtain ⟨t⟩ := h
      exact hbad ⟨F.map (J.yoneda.map (homOfLE hle)) t⟩
    · rintro ⟨y, hyC, hyU⟩
      by_contra hn
      exact hyC (le_sSup (show U ∈ B from hn) hyU)
  have hirr : IsIrreducible C := by
    refine ⟨(hmeet ⊤ |>.mp (image_top F)).mono Set.inter_subset_left, ?_⟩
    intro U V hU hV hu hv
    exact (hmeet (⟨U, hU⟩ ⊓ ⟨V, hV⟩)).mp
      ((image_inf F ⟨U, hU⟩ ⟨V, hV⟩).mpr ⟨(hmeet ⟨U, hU⟩).mpr hu, (hmeet ⟨V, hV⟩).mpr hv⟩)
  obtain ⟨x, hx⟩ := QuasiSober.sober hirr (sSup B).isOpen.isClosed_compl
  exact ⟨x, fun U => (hmeet U).trans (hx.mem_open_set_iff U.isOpen).symm⟩

private theorem stalk_finite {X : TopCat.{u}} (x : X) :
    PreservesFiniteLimits (TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x) := by
  unfold TopCat.Presheaf.stalkFunctor
  let W := (Functor.whiskeringLeft _ _ (Type u)).obj (OpenNhds.inclusion x).op
  let L := colim (J := (OpenNhds x)ᵒᵖ) (C := Type u)
  haveI : PreservesFiniteLimits (W ⋙ L) := comp_preservesFiniteLimits W L
  exact comp_preservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) (Type u)) (W ⋙ L)

private theorem stalk_image {X : TopCat.{u}} (x : X) (U : Opens X) :
    Nonempty ((TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x).obj
      ((Opens.grothendieckTopology X).yoneda.obj U)) ↔ x ∈ U := by
  let P : TopCat.Presheaf (Type u) X := ((Opens.grothendieckTopology X).yoneda.obj U).obj
  change Nonempty (P.stalk x) ↔ x ∈ U
  constructor
  · intro ⟨t⟩
    obtain ⟨V, hV, s, _⟩ := P.exists_germ_eq t
    exact (show V ⟶ U from s).le hV
  · intro hx
    exact ⟨P.germ U x hx (𝟙 U)⟩

private theorem algebraic_point (S : Scheme.{u}) (x : S) :
    ∃ p : AlgebraicGeometricPoint S, p.image = x := by
  let K := AlgebraicClosure (S.residueField x)
  let f := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K))
  refine ⟨⟨K, inferInstance, inferInstance, f ≫ S.fromSpecResidueField x⟩, ?_⟩
  exact (Scheme.Hom.comp_apply f (S.fromSpecResidueField x) (IsLocalRing.closedPoint K)).trans
    (S.fromSpecResidueField_apply x _)

private theorem image_subsingleton {X : TopCat.{u}}
    (F : OpenSheaves X ⥤ Type u) [PreservesFiniteLimits F] (U : Opens X) :
    Subsingleton (F.obj ((Opens.grothendieckTopology X).yoneda.obj U)) := by
  let J := Opens.grothendieckTopology X
  let G := J.yoneda ⋙ F
  haveI : PreservesFiniteLimits G := comp_preservesFiniteLimits J.yoneda F
  let f : U ⟶ ⊤ := homOfLE le_top
  have hm : Mono (G.map f) := inferInstance
  letI : Unique (G.obj ⊤) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj G ⊤ Limits.isTerminalTop)
  exact ⟨fun a b => (mono_iff_injective _).mp hm (Subsingleton.elim (G.map f a) (G.map f b))⟩

private noncomputable def sectionsIso {X : TopCat.{u}}
    {F : OpenSheaves X ⥤ Type u} {R : Type u ⥤ OpenSheaves X}
    (adj : F ⊣ R) :
    R ⋙ sheafToPresheaf (Opens.grothendieckTopology X) (Type u) ≅
      yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ((Opens.grothendieckTopology X).yoneda ⋙ F).op := by
  let J := Opens.grothendieckTopology X
  refine NatIso.ofComponents (fun A => NatIso.ofComponents (fun U => ?_) ?_) ?_
  · exact ((J.yonedaEquiv (X := U.unop) (F := R.obj A)).symm.trans
      (adj.homEquiv _ _).symm).toIso
  · intro U V f
    apply ConcreteCategory.hom_ext
    intro s
    change (adj.homEquiv _ _).symm (J.yonedaEquiv.symm ((R.obj A).obj.map f s)) =
      F.map (J.yoneda.map f.unop) ≫ (adj.homEquiv _ _).symm (J.yonedaEquiv.symm s)
    rw [J.yonedaEquiv_symm_map, adj.homEquiv_naturality_left_symm]
  · intro A B g
    ext U s
    change (adj.homEquiv _ _).symm (J.yonedaEquiv.symm ((R.map g).hom.app U s)) =
      (adj.homEquiv _ _).symm (J.yonedaEquiv.symm s) ≫ g
    rw [← J.yonedaEquiv_symm_naturality_right, adj.homEquiv_naturality_right_symm]

private noncomputable def leftIsoOfOpens {X : TopCat.{u}}
    {F G : OpenSheaves X ⥤ Type u} [F.IsLeftAdjoint] [G.IsLeftAdjoint]
    (e : (Opens.grothendieckTopology X).yoneda ⋙ F ≅ (Opens.grothendieckTopology X).yoneda ⋙ G) :
    F ≅ G := by
  let J := Opens.grothendieckTopology X
  let aF := Adjunction.ofIsLeftAdjoint F
  let aG := Adjunction.ofIsLeftAdjoint G
  let K := Functor.whiskeringLeft (Opens X)ᵒᵖ (Type u)ᵒᵖ (Type u)
  let e' := Functor.isoWhiskerLeft (yoneda (C := Type u)) (K.mapIso (NatIso.op e.symm))
  let eR := sectionsIso aF ≪≫ e' ≪≫ (sectionsIso aG).symm
  let r := ((fullyFaithfulSheafToPresheaf J (Type u)).whiskeringRight (Type u)).preimageIso eR
  exact (aF.ofNatIsoRight r).leftAdjointUniq aG

private theorem iso_stalk {X : TopCat.{u}}
    (F : OpenSheaves X ⥤ Type u) [F.IsLeftAdjoint] [PreservesFiniteLimits F]
    (x : X) (h : ∀ U : Opens X,
      Nonempty (F.obj ((Opens.grothendieckTopology X).yoneda.obj U)) ↔ x ∈ U) :
    Nonempty (F ≅ TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x) := by
  classical
  let J := Opens.grothendieckTopology X
  let G : OpenSheaves X ⥤ Type u :=
    TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x
  haveI : PreservesFiniteLimits G := stalk_finite x
  haveI : G.IsLeftAdjoint := inferInstanceAs
    (TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x).IsLeftAdjoint
  let e (U : Opens X) : F.obj (J.yoneda.obj U) ≃ G.obj (J.yoneda.obj U) := by
    haveI := image_subsingleton F U
    haveI := image_subsingleton G U
    have he := (h U).trans (stalk_image x U).symm
    exact equivOfSubsingletonOfSubsingleton (fun a => (he.mp ⟨a⟩).some)
      (fun b => (he.mpr ⟨b⟩).some)
  refine ⟨leftIsoOfOpens (NatIso.ofComponents (fun U => (e U).toIso) ?_)⟩
  intro U V f
  apply ConcreteCategory.hom_ext
  intro t
  exact @Subsingleton.elim _ (image_subsingleton G V) _ _

end Mo48887

open Mo48887 in
theorem OMA.solution : type_of% @OMA.S_mo_48887.main := by
  intro S F
  constructor
  · rintro ⟨hF, hL⟩
    let H : OpenSheaves S.carrier ⥤ _ := F
    haveI : H.IsLeftAdjoint := hF
    haveI : PreservesFiniteLimits H := hL
    obtain ⟨x, hx⟩ := image_point H
    obtain ⟨p, hp⟩ := algebraic_point S x
    refine ⟨x, ⟨p, hp, iso_stalk H x hx⟩, ?_⟩
    rintro y ⟨q, hq, ⟨e⟩⟩
    have hxy (U : Opens S.carrier) : y ∈ U ↔ x ∈ U := by
      rw [← hx U, ← stalk_image y U]
      exact ⟨fun ⟨t⟩ => ⟨e.inv.app _ t⟩, fun ⟨t⟩ => ⟨e.hom.app _ t⟩⟩
    exact ((specializes_iff_forall_open.mpr fun U hU => (hxy ⟨U, hU⟩).mpr).antisymm
      (specializes_iff_forall_open.mpr fun U hU => (hxy ⟨U, hU⟩).mp)).eq
  · rintro ⟨x, ⟨p, hp, ⟨e⟩⟩, _⟩
    haveI : (zariskiStalk x).IsLeftAdjoint := by
      unfold zariskiStalk
      infer_instance
    haveI : PreservesFiniteLimits (zariskiStalk x) := stalk_finite x
    exact ⟨Functor.isLeftAdjoint_of_iso e.symm, preservesFiniteLimits_of_natIso e.symm⟩
