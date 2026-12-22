import OMAStatements.S_mo_335812
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Nakayama
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.Topology.Sheaves.Stalks

/-!
## Proof of MathOverflow 335812 (Nitsure, *FGA Explained*, p. 130)

All auxiliary definitions and lemmas are `private`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_335812
open scoped TensorProduct
open scoped ZeroObject

namespace OMA.P_mo_335812

/-! ### Section 1: Stalks, supports, open-cover isomorphisms and epimorphisms -/

private lemma moduleSupport_eq_of_iso {Y : Scheme.{u}} {F G : Y.Modules} (e : F ≅ G) :
    moduleSupport F = moduleSupport G := by
  ext y
  simp only [moduleSupport, Set.mem_ofPred_eq]
  have eStalk : F.presheaf.stalk y ≅ G.presheaf.stalk y :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
      ((Scheme.Modules.toPresheaf Y).mapIso e)
  exact not_congr eStalk.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma isIso_of_stalk_isIso {Y : Scheme.{u}} {F G : Y.Modules} (φ : F ⟶ G)
    (h : ∀ y : Y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((Scheme.Modules.toPresheaf Y).map φ))) :
    IsIso φ := by
  let R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  have hApp : ∀ U : Y.Opens, IsIso (φ.val.app (Opposite.op U)) := fun U => by
    have : ∀ y : U, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y.1).map
        ((SheafOfModules.toSheaf.{u} R).map φ).1) := fun y => h y.1
    have hAb : IsIso ((forget₂ (ModuleCat (R.obj.obj (Opposite.op U))) AddCommGrpCat.{u}).map
        (φ.val.app (Opposite.op U))) :=
      TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso
        (F := (SheafOfModules.toSheaf.{u} R).obj F)
        (G := (SheafOfModules.toSheaf.{u} R).obj G)
        ((SheafOfModules.toSheaf.{u} R).map φ) U
    exact isIso_of_reflects_iso (φ.val.app (Opposite.op U))
      (forget₂ (ModuleCat (R.obj.obj (Opposite.op U))) AddCommGrpCat.{u})
  let ψ : G ⟶ F :=
    { val :=
        { app := fun U => @inv _ _ _ _ (φ.val.app U) (hApp U.unop)
          naturality := fun {U V} i => by
            have := hApp U.unop
            have := hApp V.unop
            have hnat := φ.val.naturality i
            rw [← cancel_epi (φ.val.app U), IsIso.hom_inv_id_assoc, ← Category.assoc,
              ← hnat, Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id]
            simp } }
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    have := hApp U.unop
    exact IsIso.hom_inv_id (φ.val.app U)
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    have := hApp U.unop
    exact IsIso.inv_hom_id (φ.val.app U)

private lemma isIso_of_openCover {Y : Scheme.{u}} {F G : Y.Modules} (φ : F ⟶ G)
    (W₁ W₂ : Y.Opens) (hcov : W₁ ⊔ W₂ = ⊤)
    [IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map φ)]
    [IsIso ((Scheme.Modules.restrictFunctor W₂.ι).map φ)] :
    IsIso φ := by
  refine isIso_of_stalk_isIso φ fun y => ?_
  have hy : y ∈ (W₁ ⊔ W₂ : Y.Opens) := by rw [hcov]; trivial
  have hfun : ∀ (W : Y.Opens) [IsIso ((Scheme.Modules.restrictFunctor W.ι).map φ)]
      (hyW : y ∈ W), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        ((Scheme.Modules.toPresheaf Y).map φ)) := by
    intro W _ hyW
    let x : W := ⟨y, hyW⟩
    have nat := (Scheme.Modules.restrictStalkNatIso W.ι x).hom.naturality φ
    have h₁ : IsIso (((Scheme.Modules.restrictFunctor W.ι ⋙ Scheme.Modules.toPresheaf W ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ) ≫
        (Scheme.Modules.restrictStalkNatIso W.ι x).hom.app G) := by
      change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf W).map ((Scheme.Modules.restrictFunctor W.ι).map φ)) ≫
        (Scheme.Modules.restrictStalkNatIso W.ι x).hom.app G)
      infer_instance
    rw [nat] at h₁
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictStalkNatIso W.ι x).hom.app F)
      ((Scheme.Modules.toPresheaf Y ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (W.ι x)).map φ)
  rcases hy with hy₁ | hy₂
  · exact hfun W₁ hy₁
  · exact hfun W₂ hy₂

private lemma subsingleton_sections_of_isZero {Y : Scheme.{u}} (F : Y.Modules) (hF : IsZero F)
    (W : Y.Opens) : Subsingleton Γ(F, W) := by
  have heq : (𝟙 F : F ⟶ F) = 0 := hF.eq_of_src _ _
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ s : Γ(F, W), s = 0 := fun s => by
    have h1 := congr_arg (fun f : F ⟶ F => (f.val.app (Opposite.op W)) s) heq
    have hid : ((𝟙 F : F ⟶ F).val.app (Opposite.op W)) s = s := rfl
    have hz : ((0 : F ⟶ F).val.app (Opposite.op W)) s = 0 := rfl
    rw [hid, hz] at h1
    exact h1
  rw [hzero a, hzero b]

private lemma subsingleton_stalk_of_isZero {Y : Scheme.{u}} (F : Y.Modules) (hF : IsZero F)
    (y : Y) : Subsingleton (F.presheaf.stalk y) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ z : F.presheaf.stalk y, z = 0 := fun z => by
    obtain ⟨U, hyU, s, rfl⟩ := F.presheaf.exists_germ_eq z
    have hsub : Subsingleton Γ(F, U) := subsingleton_sections_of_isZero F hF U
    rw [@Subsingleton.elim _ hsub s 0, map_zero]
  rw [hzero a, hzero b]

private lemma isZero_of_stalk_subsingleton {Y : Scheme.{u}} (F : Y.Modules)
    (h : ∀ y : Y, Subsingleton (F.presheaf.stalk y)) :
    IsZero F := by
  have : IsIso (0 : (0 : Y.Modules) ⟶ F) := by
    refine isIso_of_stalk_isIso (0 : (0 : Y.Modules) ⟶ F) fun y => ?_
    have h0 : Subsingleton ((0 : Y.Modules).presheaf.stalk y) :=
      subsingleton_stalk_of_isZero (0 : Y.Modules) (isZero_zero Y.Modules) y
    have hF : Subsingleton (F.presheaf.stalk y) := h y
    have hbij : Function.Bijective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
          ((Scheme.Modules.toPresheaf Y).map (0 : (0 : Y.Modules) ⟶ F))) :=
      ⟨fun a b _ => @Subsingleton.elim _ h0 a b, fun b => ⟨0, @Subsingleton.elim _ hF _ b⟩⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact (isZero_zero Y.Modules).of_iso (asIso (0 : (0 : Y.Modules) ⟶ F)).symm

private lemma isZero_restrict_of_disjoint_support {U Y : Scheme.{u}} (ι : U ⟶ Y)
    [IsOpenImmersion ι] (F : Y.Modules) (hdisj : ∀ x : U, ι x ∉ moduleSupport F) :
    IsZero ((Scheme.Modules.restrictFunctor ι).obj F) := by
  refine isZero_of_stalk_subsingleton _ fun x => ?_
  have hsub : Subsingleton (F.presheaf.stalk (ι x)) := by
    have := hdisj x
    simp only [moduleSupport, Set.mem_ofPred_eq, not_not] at this
    exact this
  exact ((Scheme.Modules.restrictStalkNatIso ι x).app
    F).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub

private lemma epi_of_openCover {Y : Scheme.{u}} {F G : Y.Modules} (φ : F ⟶ G)
    (W₁ W₂ : Y.Opens) (hcov : W₁ ⊔ W₂ = ⊤)
    [Epi ((Scheme.Modules.restrictFunctor W₁.ι).map φ)]
    [Epi ((Scheme.Modules.restrictFunctor W₂.ι).map φ)] :
    Epi φ := by
  suffices hzero : IsZero (cokernel φ) by
    refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
    have hsub : φ ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, hg, sub_self]
    have hfac : g₁ - g₂ = cokernel.π φ ≫ cokernel.desc φ (g₁ - g₂) hsub := by
      rw [cokernel.π_desc]
    rw [hzero.eq_of_tgt (cokernel.π φ) 0, zero_comp] at hfac
    exact sub_eq_zero.mp hfac
  refine isZero_of_stalk_subsingleton _ fun y => ?_
  have hy : y ∈ (W₁ ⊔ W₂ : Y.Opens) := by rw [hcov]; trivial
  have hfun : ∀ (W : Y.Opens) [Epi ((Scheme.Modules.restrictFunctor W.ι).map φ)]
      (hyW : y ∈ W), Subsingleton ((cokernel φ).presheaf.stalk y) := by
    intro W _ hyW
    have : (Scheme.Modules.restrictFunctor W.ι).IsLeftAdjoint :=
      ((Scheme.Modules.pullbackPushforwardAdjunction W.ι).ofNatIsoLeft
        (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm).isLeftAdjoint
    have eCok : (Scheme.Modules.restrictFunctor W.ι).obj (cokernel φ) ≅
        cokernel ((Scheme.Modules.restrictFunctor W.ι).map φ) :=
      preservesColimitIso (Scheme.Modules.restrictFunctor W.ι) (parallelPair φ 0) ≪≫
        HasColimit.isoOfNatIso (parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp))
    have hπ0 : cokernel.π ((Scheme.Modules.restrictFunctor W.ι).map φ) = 0 := by
      rw [← cancel_epi ((Scheme.Modules.restrictFunctor W.ι).map φ), cokernel.condition, comp_zero]
    have hzCok : IsZero (cokernel ((Scheme.Modules.restrictFunctor W.ι).map φ)) := by
      rw [IsZero.iff_id_eq_zero]
      rw [← cancel_epi (cokernel.π ((Scheme.Modules.restrictFunctor W.ι).map φ)),
        hπ0, zero_comp, zero_comp]
    have hz : IsZero ((Scheme.Modules.restrictFunctor W.ι).obj (cokernel φ)) :=
      hzCok.of_iso eCok
    let x : W := ⟨y, hyW⟩
    have hsub : Subsingleton
        (((Scheme.Modules.restrictFunctor W.ι).obj (cokernel φ)).presheaf.stalk x) :=
      subsingleton_stalk_of_isZero _ hz x
    exact ((Scheme.Modules.restrictStalkNatIso W.ι x).app
      (cokernel φ)).symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsub
  rcases hy with hy₁ | hy₂
  · exact hfun W₁ hy₁
  · exact hfun W₂ hy₂

/-! ### Section 2: Preservation of `IsFinitePresentation` -/

private noncomputable def presentationOfIsZero {Y : Scheme.{u}} (F : Y.Modules) (hF : IsZero F) :
    SheafOfModules.Presentation F := by
  let R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let F' : SheafOfModules.{u} R := F
  have hF' : IsZero F' := hF
  have hFree : IsZero (SheafOfModules.free (R := R) PEmpty.{u + 1}) := by
    rw [IsZero.iff_id_eq_zero]
    exact (SheafOfModules.freeHomEquiv _).injective (funext fun x => x.elim)
  let g : SheafOfModules.free (R := R) PEmpty.{u + 1} ⟶ F' := 0
  let f : SheafOfModules.free (R := R) PEmpty.{u + 1} ⟶
      SheafOfModules.free (R := R) PEmpty.{u + 1} := 0
  exact SheafOfModules.presentationOfIsCokernelFree f g comp_zero
    (CokernelCofork.IsColimit.ofπ (f := f) (g := g) (eq := comp_zero)
      (fun {W} _ _ => (0 : F' ⟶ W))
      (fun {W} _ _ => hFree.eq_of_src _ _)
      (fun {W} _ _ _ _ => hF'.eq_of_src _ _))

private lemma isFinitePresentation_of_isZero {Y : Scheme.{u}} (F : Y.Modules) (hF : IsZero F) :
    F.IsFinitePresentation := by
  let R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let F' : SheafOfModules.{u} R := F
  let P : SheafOfModules.Presentation F' := presentationOfIsZero F hF
  constructor
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro _
  exact ⟨⟨(inferInstance : Finite PEmpty.{u + 1})⟩, ⟨(inferInstance : Finite PEmpty.{u + 1})⟩⟩


private lemma opensMap_final {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    (TopologicalSpace.Opens.map g.base).Final := by
  constructor
  intro U
  let t : StructuredArrow U (TopologicalSpace.Opens.map g.base) :=
    StructuredArrow.mk (Y := (⊤ : Z.Opens)) (homOfLE le_top)
  have : Nonempty (StructuredArrow U (TopologicalSpace.Opens.map g.base)) := ⟨t⟩
  exact zigzag_isConnected fun a b =>
    Relation.ReflTransGen.trans (b := t)
      (Relation.ReflTransGen.single (Or.inl ⟨StructuredArrow.homMk (homOfLE le_top)
        (Subsingleton.elim _ _)⟩))
      (Relation.ReflTransGen.single (Or.inr ⟨StructuredArrow.homMk (homOfLE le_top)
        (Subsingleton.elim _ _)⟩))

private noncomputable def pullbackUnitIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    SheafOfModules.unit.{u} Y.ringCatSheaf ≅
      (Scheme.Modules.pullback g).obj (SheafOfModules.unit.{u} Z.ringCatSheaf) := by
  let RZ : Sheaf (Opens.grothendieckTopology Z) RingCat.{u} := Z.ringCatSheaf
  let RY : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let φ : RZ ⟶ ((TopologicalSpace.Opens.map g.base).sheafPushforwardContinuous
      RingCat.{u} (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)).obj RY :=
    g.toRingCatSheafHom
  haveI : (TopologicalSpace.Opens.map g.base).Final := opensMap_final g
  haveI : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  exact (asIso (SheafOfModules.pullbackObjUnitToUnit.{u} φ)).symm

private lemma isFinitePresentation_pullback {Y Z : Scheme.{u}} (g : Y ⟶ Z) (G : Z.Modules)
    [G.IsFinitePresentation] :
    ((Scheme.Modules.pullback g).obj G).IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData G
  have hcovZ : ⨆ i, σ.X i = ⊤ := (Opens.coversTop_iff (U := σ.X)).mp σ.coversTop
  have hcovY : (Opens.grothendieckTopology Y).CoversTop (fun i : σ.I => g ⁻¹ᵁ σ.X i) := by
    rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, eq_top_iff]
    intro y _
    have hgy : g y ∈ ⨆ i, σ.X i := by rw [hcovZ]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hgy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  let gRes (i : σ.I) : ((g ⁻¹ᵁ σ.X i : Y.Opens) : Scheme.{u}) ⟶ ((σ.X i : Z.Opens) : Scheme.{u}) :=
    IsOpenImmersion.lift (Scheme.Opens.ι (σ.X i)) ((g ⁻¹ᵁ σ.X i).ι ≫ g) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨g x.1, x.2⟩, rfl⟩)
  let Ffun (i : σ.I) :=
    (Scheme.Modules.overEquiv (σ.X i)).functor ⋙
      Scheme.Modules.pullback (gRes i) ⋙
      (Scheme.Modules.overEquiv (g ⁻¹ᵁ σ.X i)).inverse
  have hPres (i : σ.I) : PreservesColimitsOfSize.{u, u} (Ffun i) := inferInstance
  let ηUnit (i : σ.I) :
      SheafOfModules.unit.{u} (Y.ringCatSheaf.over (g ⁻¹ᵁ σ.X i)) ≅
        (Ffun i).obj (SheafOfModules.unit.{u} (Z.ringCatSheaf.over (σ.X i))) :=
    ((g ⁻¹ᵁ σ.X i).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm ≪≫
      (Scheme.Modules.overEquiv (g ⁻¹ᵁ σ.X i)).inverse.mapIso (pullbackUnitIso (gRes i)) ≪≫
      (Scheme.Modules.overEquiv (g ⁻¹ᵁ σ.X i)).inverse.mapIso
        ((Scheme.Modules.pullback (gRes i)).mapIso
          ((σ.X i).sheafOfModulesEquivOverUnit Z.ringCatSheaf).symm)
  let eObj (i : σ.I) :
      (Ffun i).obj (G.over (σ.X i)) ≅ ((Scheme.Modules.pullback g).obj G).over (g ⁻¹ᵁ σ.X i) :=
    (Scheme.Modules.overEquiv (g ⁻¹ᵁ σ.X i)).inverse.mapIso
      ((Scheme.Modules.pullback (gRes i)).mapIso
          ((Scheme.Modules.overFunctorEquiv (σ.X i)).app G ≪≫
            (Scheme.Modules.restrictFunctorIsoPullback (Scheme.Opens.ι (σ.X i))).app G) ≪≫
        (Scheme.Modules.pullbackComp (gRes i) (Scheme.Opens.ι (σ.X i))).app G ≪≫
        (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac (Scheme.Opens.ι (σ.X i)) _ _)).app G ≪≫
        ((Scheme.Modules.pullbackComp (g ⁻¹ᵁ σ.X i).ι g).app G).symm ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback (g ⁻¹ᵁ σ.X i).ι).app _).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (g ⁻¹ᵁ σ.X i)).app _).symm) ≪≫
      ((Scheme.Modules.overEquiv (g ⁻¹ᵁ σ.X i)).unitIso.app _).symm
  let RY : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let τ : SheafOfModules.QuasicoherentData (R := RY) ((Scheme.Modules.pullback g).obj G) :=
    { I := σ.I
      X := fun i => g ⁻¹ᵁ σ.X i
      coversTop := hcovY
      presentation := fun i =>
        ((σ.presentation i).map (Ffun i) (ηUnit i)).ofIsIso (eObj i).hom }
  constructor
  refine ⟨τ, ?_⟩
  constructor
  intro i
  have hfin : (σ.presentation i).IsFinite := hσ.isFinite_presentation i
  have hmapFin : ((σ.presentation i).map (Ffun i) (ηUnit i)).IsFinite :=
    ⟨⟨hfin.isFiniteType_generators.finite⟩, ⟨hfin.isFiniteType_relations.finite⟩⟩
  exact inferInstance

private noncomputable def presentationOfOpenRestrict {Y : Scheme.{u}} (F : Y.Modules)
    (W : Y.Opens) (V : W.toScheme.Opens)
    (P : (((Scheme.Modules.restrictFunctor W.ι).obj F).over V).Presentation) [P.IsFinite] :
    { Q : (F.over (W.ι ''ᵁ V)).Presentation // Q.IsFinite } := by
  let eOpen : ((W.ι ''ᵁ V : Y.Opens) : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
    IsOpenImmersion.lift (V.ι ≫ W.ι) (W.ι ''ᵁ V).ι (by
      rintro _ ⟨⟨x, ⟨y, hyV, rfl⟩⟩, rfl⟩
      exact ⟨⟨y, hyV⟩, rfl⟩)
  have heOpen_imm : IsOpenImmersion eOpen := by
    have hfac : eOpen ≫ (V.ι ≫ W.ι) = (W.ι ''ᵁ V).ι := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (eOpen ≫ (V.ι ≫ W.ι)) := by rw [hfac]; infer_instance
    exact IsOpenImmersion.of_comp eOpen (V.ι ≫ W.ι)
  let F₁ := (Scheme.Modules.overEquiv V).functor
  let F₂ := Scheme.Modules.restrictFunctor eOpen
  let F₃ := (Scheme.Modules.overEquiv (W.ι ''ᵁ V)).inverse
  let Ffun := F₁ ⋙ F₂ ⋙ F₃
  have : PreservesColimitsOfSize.{u, u} Ffun := inferInstance
  let ηUnit :
      SheafOfModules.unit.{u} (Y.ringCatSheaf.over (W.ι ''ᵁ V)) ≅
        Ffun.obj (SheafOfModules.unit.{u} (W.toScheme.ringCatSheaf.over V)) :=
    ((W.ι ''ᵁ V).sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm ≪≫
      F₃.mapIso (Scheme.Modules.restrictUnitIso eOpen).symm ≪≫
      F₃.mapIso (F₂.mapIso (V.sheafOfModulesEquivOverUnit W.toScheme.ringCatSheaf).symm)
  let e1 : F₂.obj (F₁.obj (((Scheme.Modules.restrictFunctor W.ι).obj F).over V)) ≅
      F₂.obj ((Scheme.Modules.restrictFunctor (V.ι ≫ W.ι)).obj F) :=
    F₂.mapIso ((Scheme.Modules.overFunctorEquiv V).app _ ≪≫
      ((Scheme.Modules.restrictFunctorComp V.ι W.ι).app F).symm)
  let e2 : F₂.obj ((Scheme.Modules.restrictFunctor (V.ι ≫ W.ι)).obj F) ≅
      (Scheme.Modules.overEquiv (W.ι ''ᵁ V)).functor.obj (F.over (W.ι ''ᵁ V)) :=
    ((Scheme.Modules.restrictFunctorComp eOpen (V.ι ≫ W.ι)).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (IsOpenImmersion.lift_fac (V.ι ≫ W.ι) _ _)).app F ≪≫
      ((Scheme.Modules.overFunctorEquiv (W.ι ''ᵁ V)).app F).symm
  let eObj : Ffun.obj (((Scheme.Modules.restrictFunctor W.ι).obj F).over V) ≅
      F.over (W.ι ''ᵁ V) :=
    F₃.mapIso (e1 ≪≫ e2) ≪≫ ((Scheme.Modules.overEquiv (W.ι ''ᵁ V)).unitIso.app _).symm
  have h1 : (P.map Ffun ηUnit).IsFinite :=
    ⟨⟨(inferInstance : Finite P.generators.I)⟩, ⟨(inferInstance : Finite P.relations.I)⟩⟩
  exact ⟨(P.map Ffun ηUnit).ofIsIso eObj.hom, inferInstance⟩

private lemma isFinitePresentation_of_openCover {Y : Scheme.{u}} (F : Y.Modules)
    (W₁ W₂ : Y.Opens) (hcov : W₁ ⊔ W₂ = ⊤)
    [((Scheme.Modules.restrictFunctor W₁.ι).obj F).IsFinitePresentation]
    [((Scheme.Modules.restrictFunctor W₂.ι).obj F).IsFinitePresentation] :
    F.IsFinitePresentation := by
  obtain ⟨σ₁, hσ₁⟩ :=
    SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.restrictFunctor W₁.ι).obj F)
  obtain ⟨σ₂, hσ₂⟩ :=
    SheafOfModules.IsFinitePresentation.exists_quasicoherentData
      ((Scheme.Modules.restrictFunctor W₂.ι).obj F)
  have hcov1 : ⨆ i, σ₁.X i = ⊤ := (Opens.coversTop_iff (U := σ₁.X)).mp σ₁.coversTop
  have hcov2 : ⨆ i, σ₂.X i = ⊤ := (Opens.coversTop_iff (U := σ₂.X)).mp σ₂.coversTop
  let U : σ₁.I ⊕ σ₂.I → Y.Opens :=
    Sum.elim (fun i => W₁.ι ''ᵁ σ₁.X i) (fun j => W₂.ι ''ᵁ σ₂.X j)
  have hcovU : (Opens.grothendieckTopology Y).CoversTop U := by
    rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, eq_top_iff]
    intro y _
    have hy : y ∈ (W₁ ⊔ W₂ : Y.Opens) := by rw [hcov]; trivial
    rcases hy with hy₁ | hy₂
    · have hmem : (⟨y, hy₁⟩ : W₁) ∈ ⨆ i, σ₁.X i := by rw [hcov1]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inl i, ⟨⟨y, hy₁⟩, hi, rfl⟩⟩
    · have hmem : (⟨y, hy₂⟩ : W₂) ∈ ⨆ i, σ₂.X i := by rw [hcov2]; trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inr j, ⟨⟨y, hy₂⟩, hj, rfl⟩⟩
  let RY : Sheaf (Opens.grothendieckTopology Y) RingCat.{u} := Y.ringCatSheaf
  let τ : SheafOfModules.QuasicoherentData (R := RY) F :=
    { I := σ₁.I ⊕ σ₂.I
      X := U
      coversTop := hcovU
      presentation := fun k => match k with
        | Sum.inl i =>
          have := hσ₁.isFinite_presentation i
          (presentationOfOpenRestrict F W₁ (σ₁.X i) (σ₁.presentation i)).1
        | Sum.inr j =>
          have := hσ₂.isFinite_presentation j
          (presentationOfOpenRestrict F W₂ (σ₂.X j) (σ₂.presentation j)).1 }
  constructor
  refine ⟨τ, ?_⟩
  constructor
  intro k
  cases k with
  | inl i =>
    have := hσ₁.isFinite_presentation i
    exact (presentationOfOpenRestrict F W₁ (σ₁.X i) (σ₁.presentation i)).2
  | inr j =>
    have := hσ₂.isFinite_presentation j
    exact (presentationOfOpenRestrict F W₂ (σ₂.X j) (σ₂.presentation j)).2


/-! ### Section 3: Affine base change for `tilde` and pullback of support -/

private noncomputable def pushforwardΓNatIso {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents
    (fun M => (TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙
      (evaluation _ _).obj (Opposite.op ⊤)).mapIso ((pushforwardCompModulesSpecToSheafIso φ).app M))
    (fun {M N} f => by
      have h := congr_arg
        (fun α => ((TopCat.Sheaf.forget (ModuleCat R) (Spec R)).map α).app (Opposite.op ⊤))
        ((pushforwardCompModulesSpecToSheafIso φ).hom.naturality f)
      exact h)

private noncomputable def pullbackTildeNatIso {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  let adj₁ := (tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
  let adj₂ := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))
  (adj₁.leftAdjointUniq (adj₂.ofNatIsoRight (pushforwardΓNatIso φ).symm))

private noncomputable def pullback_tildeIso {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj M) :=
  (pullbackTildeNatIso φ).app M

private lemma subsingleton_localized_extendScalars_iff
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (q : PrimeSpectrum B) :
    Subsingleton (LocalizedModule q.asIdeal.primeCompl (B ⊗[A] M)) ↔
      Subsingleton (LocalizedModule (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl M) := by
  classical
  let p := PrimeSpectrum.comap (algebraMap A B) q
  constructor
  · intro hq
    by_contra hp
    let Ap := Localization.AtPrime p.asIdeal
    let Mp := LocalizedModule p.asIdeal.primeCompl M
    have hfinMp : Module.Finite Ap Mp := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
      refine ⟨⟨s.image (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M), ?_⟩⟩
      rw [eq_top_iff]
      intro z _
      induction z using LocalizedModule.induction_on with
      | h m u =>
        have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
        have hmk : LocalizedModule.mk m u =
            (Localization.mk 1 u : Ap) • LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m := by
          simp [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk]
        rw [hmk]
        refine Submodule.smul_mem _ _ ?_
        refine Submodule.span_induction (p := fun x _ =>
            LocalizedModule.mkLinearMap p.asIdeal.primeCompl M x ∈
              Submodule.span Ap (s.image (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) : Set Mp))
          ?_ ?_ ?_ ?_ hm
        · intro x hx
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        · simp
        · intro x y _ _ hx hy
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          rw [LinearMap.map_smul, ← algebraMap_smul Ap a]
          exact Submodule.smul_mem _ _ hx
    have htop_ne : (⊤ : Submodule Ap Mp) ≠ ⊥ := by
      intro hbot
      apply hp
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Submodule Ap Mp) := by rw [← hbot]; trivial
      have hy : y ∈ (⊥ : Submodule Ap Mp) := by rw [← hbot]; trivial
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]
    have hnak : IsLocalRing.maximalIdeal Ap • (⊤ : Submodule Ap Mp) ≠ ⊤ := by
      intro heq
      apply htop_ne
      exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal Ap)
        (⊤ : Submodule Ap Mp) (Module.Finite.fg_top) (by rw [heq])
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ (by simp)])
    let N : Submodule Ap Mp := IsLocalRing.maximalIdeal Ap • ⊤
    let V := Mp ⧸ N
    have hV_nontriv : Nontrivial V := Submodule.Quotient.nontrivial_iff.mpr hnak
    let : Module (IsLocalRing.ResidueField Ap) V :=
      { smul := fun r v => Quotient.liftOn' r (fun a => a • v) (fun a b hab => by
          rw [← sub_eq_zero, ← sub_smul]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N v
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          rw [Submodule.quotientRel_def] at hab
          exact Submodule.smul_mem_smul hab trivial)
        one_smul := fun v => one_smul Ap v
        mul_smul := fun r s v => Quotient.inductionOn₂' r s fun a b => mul_smul a b v
        smul_zero := fun r => Quotient.inductionOn' r fun a => smul_zero a
        smul_add := fun r v w => Quotient.inductionOn' r fun a => smul_add a v w
        add_smul := fun r s v => Quotient.inductionOn₂' r s fun a b => add_smul a b v
        zero_smul := fun v => zero_smul Ap v }
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let κ := IsLocalRing.ResidueField Ap
    let bV := Module.Basis.ofVectorSpace κ V
    have hne : ∃ i, bV.repr v₀ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv₀
      exact bV.repr.injective (by ext i; simp [hall i])
    obtain ⟨i₀, hi₀⟩ := hne
    let ℓ : V →ₗ[κ] κ := (Finsupp.lapply i₀).comp bV.repr.toLinearMap
    have hℓv : ℓ v₀ ≠ 0 := hi₀
    let K := FractionRing (B ⧸ q.asIdeal)
    let toK : B →+* K := (algebraMap (B ⧸ q.asIdeal) K).comp (Ideal.Quotient.mk q.asIdeal)
    have htoK_unit : ∀ u : p.asIdeal.primeCompl, IsUnit ((toK.comp (algebraMap A B)) u.1) := fun u => by
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 : Ideal.Quotient.mk q.asIdeal (algebraMap A B u.1) = 0 :=
        (IsFractionRing.injective (B ⧸ q.asIdeal) K) (by simpa [toK] using h0)
      rw [Ideal.Quotient.eq_zero_iff_mem] at h1
      exact u.2 h1
    let ApToK : Ap →+* K := IsLocalization.lift (g := toK.comp (algebraMap A B)) htoK_unit
    have hLocalHom : IsLocalHom ApToK := by
      constructor
      intro a ha
      by_contra hnu
      obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
      have hx : x ∈ p.asIdeal := by
        by_contra hxp
        apply hnu
        have hxu : IsUnit (algebraMap A Ap x) :=
          IsLocalization.map_units (M := p.asIdeal.primeCompl) Ap ⟨x, hxp⟩
        have hspec : algebraMap A Ap u.1 * IsLocalization.mk' Ap x u = algebraMap A Ap x :=
          IsLocalization.mk'_spec' Ap x u
        exact isUnit_of_mul_isUnit_right (hspec.symm ▸ hxu)
      have hzero : ApToK (IsLocalization.mk' Ap x u) = 0 := by
        have hspec : (toK.comp (algebraMap A B)) u.1 * ApToK (IsLocalization.mk' Ap x u) =
            (toK.comp (algebraMap A B)) x := by
          rw [← IsLocalization.lift_eq (S := Ap) (g := toK.comp (algebraMap A B)) htoK_unit u.1,
            ← map_mul, IsLocalization.mk'_spec',
            IsLocalization.lift_eq (S := Ap) (g := toK.comp (algebraMap A B)) htoK_unit x]
        have hx0 : (toK.comp (algebraMap A B)) x = 0 := by
          simp only [RingHom.comp_apply, toK]
          have hxB : algebraMap A B x ∈ q.asIdeal := hx
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxB, map_zero]
        rw [hx0] at hspec
        exact (IsUnit.mul_right_eq_zero (htoK_unit u)).mp hspec
      exact ha.ne_zero hzero
    let κToK : κ →+* K := IsLocalRing.ResidueField.lift ApToK
    let ψ : M →ₗ[A] K :=
      { toFun := fun m => κToK (ℓ (Submodule.Quotient.mk
          (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m)))
        map_add' := fun m₁ m₂ => by
          rw [map_add, Submodule.Quotient.mk_add, map_add, map_add]
        map_smul' := fun a m => by
          simp only [LinearMap.map_smul, RingHom.id_apply]
          rw [← algebraMap_smul Ap a, Submodule.Quotient.mk_smul]
          have h1 : (algebraMap A Ap a) • Submodule.Quotient.mk (p := N)
              (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m) =
              (IsLocalRing.residue Ap (algebraMap A Ap a)) •
                Submodule.Quotient.mk (p := N)
                  (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m) := rfl
          rw [h1, LinearMap.map_smul, smul_eq_mul, map_mul]
          have h2 : κToK (IsLocalRing.residue Ap (algebraMap A Ap a)) = toK (algebraMap A B a) := by
            change (κToK.comp (IsLocalRing.residue Ap)) (algebraMap A Ap a) = toK (algebraMap A B a)
            rw [IsLocalRing.ResidueField.lift_comp_residue]
            exact IsLocalization.lift_eq (g := toK.comp (algebraMap A B)) htoK_unit a
          rw [h2, Algebra.smul_def, IsScalarTower.algebraMap_apply A B K,
            IsScalarTower.algebraMap_apply B (B ⧸ q.asIdeal) K]
          rfl }
    obtain ⟨z₀, hz₀⟩ := Submodule.Quotient.mk_surjective N v₀
    induction z₀ using LocalizedModule.induction_on with
    | h m₀ u₀ =>
      have hψm₀ : ψ m₀ ≠ 0 := by
        intro h0
        have hℓ0 : ℓ (Submodule.Quotient.mk (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m₀)) = 0 :=
          κToK.injective (by simpa [ψ] using h0)
        have hz0 : Submodule.Quotient.mk (p := N) (LocalizedModule.mk m₀ u₀) =
            (IsLocalRing.residue Ap (Localization.mk 1 u₀)) •
              Submodule.Quotient.mk (p := N)
                (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m₀) := by
          change Submodule.Quotient.mk (p := N) (LocalizedModule.mk m₀ u₀) =
            (Localization.mk 1 u₀ : Ap) • Submodule.Quotient.mk (p := N)
              (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m₀)
          rw [← Submodule.Quotient.mk_smul]
          congr 1
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk]
          simp
        rw [← hz₀, hz0, LinearMap.map_smul, hℓ0, smul_zero] at hℓv
        exact hℓv rfl
      let Φ : B ⊗[A] M →ₗ[A] K := TensorProduct.lift
        { toFun := fun b =>
            { toFun := fun m => toK b * ψ m
              map_add' := fun m₁ m₂ => by rw [map_add, mul_add]
              map_smul' := fun a m => by
                simp only [LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def]
                ring }
          map_add' := fun b₁ b₂ => by ext m; simp [add_mul]
          map_smul' := fun a b => by
            ext m
            simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, map_mul,
              LinearMap.smul_apply, RingHom.id_apply,
              IsScalarTower.algebraMap_apply A B K,
              IsScalarTower.algebraMap_apply B (B ⧸ q.asIdeal) K]
            change toK (algebraMap A B a) * toK b * ψ m =
              toK (algebraMap A B a) * (toK b * ψ m)
            ring }
      have h0q : LocalizedModule.mk (1 ⊗ₜ[A] m₀ : B ⊗[A] M) (1 : q.asIdeal.primeCompl) = 0 :=
        @Subsingleton.elim _ hq _ _
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0q
      obtain ⟨w, hw⟩ := h0q
      simp only [one_smul, smul_zero] at hw
      have hw' : w.1 • ((1 : B) ⊗ₜ[A] m₀) = 0 := hw
      have hΦ0 : Φ (w.1 • (1 ⊗ₜ[A] m₀)) = 0 := by rw [hw', map_zero]
      have hΦ1 : Φ (w.1 • (1 ⊗ₜ[A] m₀)) = toK w.1 * ψ m₀ := by
        change Φ ((w.1 * 1) ⊗ₜ[A] m₀) = toK w.1 * ψ m₀
        simp [Φ]
      rw [hΦ1] at hΦ0
      have hw_ne : toK w.1 ≠ 0 := by
        intro h0
        have h1 : Ideal.Quotient.mk q.asIdeal w.1 = 0 :=
          (IsFractionRing.injective (B ⧸ q.asIdeal) K) (by simpa [toK] using h0)
        rw [Ideal.Quotient.eq_zero_iff_mem] at h1
        exact w.2 h1
      exact (mul_ne_zero hw_ne hψm₀) hΦ0
  · intro hp
    refine ⟨fun x y => ?_⟩
    have hzero : ∀ z : LocalizedModule q.asIdeal.primeCompl (B ⊗[A] M), z = 0 := fun z => by
      induction z using LocalizedModule.induction_on with
      | h t u =>
        suffices ∃ w : q.asIdeal.primeCompl, w.1 • t = 0 by
          obtain ⟨w, hw⟩ := this
          rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
          exact ⟨w, by simp only [one_smul, smul_zero]; exact hw⟩
        refine TensorProduct.induction_on t ⟨1, by simp⟩ (fun b m => ?_) (fun t₁ t₂ h₁ h₂ => ?_)
        · have hm0 : LocalizedModule.mk m (1 : p.asIdeal.primeCompl) = 0 := @Subsingleton.elim _ hp _ _
          rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hm0
          obtain ⟨s, hs⟩ := hm0
          simp only [one_smul, smul_zero] at hs
          refine ⟨⟨algebraMap A B s.1, s.2⟩, ?_⟩
          change (algebraMap A B s.1 * b) ⊗ₜ[A] m = 0
          have hs' : s.1 • m = 0 := hs
          rw [← Algebra.smul_def, TensorProduct.smul_tmul, hs', TensorProduct.tmul_zero]
        · obtain ⟨w₁, hw₁⟩ := h₁
          obtain ⟨w₂, hw₂⟩ := h₂
          refine ⟨w₁ * w₂, ?_⟩
          rw [Submonoid.coe_mul, smul_add, mul_smul, mul_smul, hw₂, smul_zero, add_zero,
            smul_comm, hw₁, smul_zero]
    rw [hzero x, hzero y]

private lemma subsingleton_tilde_stalk_iff {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (x : PrimeSpectrum R) :
    Subsingleton ((tilde M).presheaf.stalk x) ↔
      Subsingleton (LocalizedModule x.asIdeal.primeCompl M) := by
  let x' : PrimeSpectrum.Top R := x
  have : x'.asIdeal.IsPrime := x.isPrime
  have h : ∀ (N : ModuleCat.{u} R) (f : M ⟶ N) [IsLocalizedModule x'.asIdeal.primeCompl f.hom],
      Subsingleton N ↔ Subsingleton (LocalizedModule x'.asIdeal.primeCompl M) := fun N f _ =>
    (IsLocalizedModule.iso x'.asIdeal.primeCompl f.hom).toEquiv.symm.subsingleton_congr
  exact h _ (tilde.toStalk M x')

private lemma finite_of_finitePresentation_spec {R : CommRingCat.{u}}
    (M : (Spec R).Modules) (P : M.Presentation) (hP : P.IsFinite) :
    Module.Finite R (moduleSpecΓFunctor.obj M) := by
  have : IsIso M.fromTildeΓ := isIso_fromTildeΓ_of_presentation M P
  have : Finite P.generators.I := hP.isFiniteType_generators.1
  let e₁ : (tilde.functor R).obj (ModuleCat.of R (P.generators.I →₀ R)) ≅
      SheafOfModules.free P.generators.I := tildeFinsupp (R := R) P.generators.I
  let e₂ : (tilde.functor R).obj (moduleSpecΓFunctor.obj M) ≅ M :=
    @asIso _ _ _ _ M.fromTildeΓ (isIso_fromTildeΓ_of_presentation M P)
  let p : (tilde.functor R).obj (ModuleCat.of R (P.generators.I →₀ R)) ⟶
      (tilde.functor R).obj (moduleSpecΓFunctor.obj M) :=
    e₁.hom ≫ P.generators.π ≫ e₂.inv
  have hp : Epi p := by
    have h1 : Epi e₁.hom :=
      @IsIso.epi_of_iso _ _ _ _ e₁.hom ⟨⟨e₁.inv, e₁.hom_inv_id, e₁.inv_hom_id⟩⟩
    have h2 : Epi P.generators.π := P.generators.epi
    have h3 : Epi e₂.inv :=
      @IsIso.epi_of_iso _ _ _ _ e₂.inv ⟨⟨e₂.hom, e₂.inv_hom_id, e₂.hom_inv_id⟩⟩
    have h23 : Epi (P.generators.π ≫ e₂.inv) := @epi_comp _ _ _ _ _ P.generators.π h2 e₂.inv h3
    exact @epi_comp _ _ _ _ _ e₁.hom h1 (P.generators.π ≫ e₂.inv) h23
  let f : ModuleCat.of R (P.generators.I →₀ R) ⟶ moduleSpecΓFunctor.obj M :=
    (tilde.fullyFaithfulFunctor (R := R)).preimage p
  have hf_epi : Epi f := by
    constructor
    intro Z g₁ g₂ hg
    apply (tilde.fullyFaithfulFunctor (R := R)).map_injective
    have h1 : (tilde.functor R).map (f ≫ g₁) = (tilde.functor R).map (f ≫ g₂) := by rw [hg]
    simp only [Functor.map_comp] at h1
    dsimp only [f] at h1
    rw [Functor.FullyFaithful.map_preimage] at h1
    exact hp.left_cancellation _ _ h1
  have hf_surj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hf_epi
  have : Module.Finite R (P.generators.I →₀ R) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis P.generators.I R (P.generators.I →₀ R))
  exact Module.Finite.of_surjective f.hom hf_surj

private lemma subsingleton_stalk_of_iso {Y : Scheme.{u}} {F G : Y.Modules}
    (e : F ≅ G) (y : Y) :
    Subsingleton (F.presheaf.stalk y) ↔ Subsingleton (G.presheaf.stalk y) := by
  let e_stalk := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
    ((Scheme.Modules.toPresheaf Y).mapIso e)
  exact e_stalk.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma subsingleton_stalk_pullback_openImmersion {U Y : Scheme.{u}}
    (ι : U ⟶ Y) [IsOpenImmersion ι] (G : Y.Modules) (u : U) :
    Subsingleton (((Scheme.Modules.pullback ι).obj G).presheaf.stalk u) ↔
      Subsingleton (G.presheaf.stalk (ι u)) := by
  have h1 := subsingleton_stalk_of_iso ((Scheme.Modules.restrictFunctorIsoPullback ι).app G).symm u
  rw [h1]
  let e_stalk := (Scheme.Modules.restrictStalkNatIso ι u).app G
  exact e_stalk.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma moduleSupport_pullback {Y Z : Scheme.{u}} (g : Y ⟶ Z) (G : Z.Modules)
    [G.IsFinitePresentation] :
    moduleSupport ((Scheme.Modules.pullback g).obj G) = g ⁻¹' (moduleSupport G) := by
  ext y
  simp only [moduleSupport, Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not]
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData G
  have hcov : ⨆ i, σ.X i = ⊤ := (Opens.coversTop_iff (U := σ.X)).mp σ.coversTop
  obtain ⟨i, hgi⟩ : ∃ i, g y ∈ σ.X i := by
    have hmem : g y ∈ ⨆ i, σ.X i := by rw [hcov]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hmem
  obtain ⟨U, hU, hgyU, hUWi⟩ := exists_isAffineOpen_mem_and_subset hgi
  obtain ⟨V, hV, hyV, hVgU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U) hgyU
  have hU_range : Set.range hU.fromSpec = (U : Set Z) := hU.range_fromSpec
  have hV_range : Set.range hV.fromSpec = (V : Set Y) := hV.range_fromSpec
  obtain ⟨q, hq⟩ : ∃ q : Spec Γ(Y, V), hV.fromSpec q = y := by
    have : y ∈ Set.range hV.fromSpec := hV_range.symm ▸ hyV
    exact this
  let φ : Γ(Z, U) ⟶ Γ(Y, V) := g.appLE U V hVgU
  have hcomm : Spec.map φ ≫ hU.fromSpec = hV.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hV hVgU
  have hp : hU.fromSpec (Spec.map φ q) = g y := by
    change (Spec.map φ ≫ hU.fromSpec) q = g y
    rw [hcomm]; exact congr_arg g hq
  let GU : (Spec Γ(Z, U)).Modules := (Scheme.Modules.pullback hU.fromSpec).obj G
  have hGU_pres : Nonempty { Q : GU.Presentation // Q.IsFinite } := by
    have hUWi' : Set.range hU.fromSpec ⊆ Set.range (Scheme.Opens.ι (σ.X i)) := by
      rw [hU_range, Scheme.Opens.range_ι]; exact hUWi
    let k : Spec Γ(Z, U) ⟶ Scheme.Opens.toScheme (σ.X i) :=
      IsOpenImmersion.lift (Scheme.Opens.ι (σ.X i)) hU.fromSpec hUWi'
    have hk : k ≫ Scheme.Opens.ι (σ.X i) = hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion k := IsOpenImmersion.of_comp k (Scheme.Opens.ι (σ.X i))
    let F : SheafOfModules.{u} (Z.ringCatSheaf.over (σ.X i)) ⥤
        SheafOfModules.{u} (Spec Γ(Z, U)).ringCatSheaf :=
      (Scheme.Modules.overEquiv (σ.X i)).functor ⋙ Scheme.Modules.restrictFunctor k
    let GU' : SheafOfModules.{u} (Spec Γ(Z, U)).ringCatSheaf := GU
    let e1 : F.obj (G.over (σ.X i)) ≅ GU' :=
      (Scheme.Modules.restrictFunctor k).mapIso ((Scheme.Modules.overFunctorEquiv (σ.X i)).app G) ≪≫
        ((Scheme.Modules.restrictFunctorComp k (Scheme.Opens.ι (σ.X i))).app G).symm ≪≫
        (Scheme.Modules.restrictFunctorCongr hk).app G ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app G
    have : (Scheme.Modules.restrictFunctor k).IsLeftAdjoint :=
      (Scheme.Modules.restrictAdjunction k).isLeftAdjoint
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor k) := inferInstance
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv (σ.X i)).functor := inferInstance
    have : PreservesColimitsOfSize.{u, u} F :=
      Limits.comp_preservesColimits (Scheme.Modules.overEquiv (σ.X i)).functor
        (Scheme.Modules.restrictFunctor k)
    have := hσ.isFinite_presentation i
    let Qmap := (σ.presentation i).map F (Scheme.Modules.restrictUnitIso k).symm
    have : IsIso e1.hom := ⟨⟨e1.inv, e1.hom_inv_id, e1.inv_hom_id⟩⟩
    exact ⟨⟨Qmap.ofIsIso e1.hom,
      ⟨⟨(inferInstance : Finite (σ.presentation i).generators.I)⟩,
       ⟨(inferInstance : Finite (σ.presentation i).relations.I)⟩⟩⟩⟩
  obtain ⟨⟨QGU, hQGU⟩⟩ := hGU_pres
  have : IsIso GU.fromTildeΓ := isIso_fromTildeΓ_of_presentation GU QGU
  let M : ModuleCat.{u} Γ(Z, U) := moduleSpecΓFunctor.obj GU
  have : Module.Finite Γ(Z, U) M := finite_of_finitePresentation_spec GU QGU hQGU
  let eGU : tilde M ≅ GU :=
    @asIso _ _ _ _ GU.fromTildeΓ (isIso_fromTildeΓ_of_presentation GU QGU)
  let e_pull : (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback g).obj G) ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj M) :=
    (Scheme.Modules.pullbackComp hV.fromSpec g).app G ≪≫
      (Scheme.Modules.pullbackCongr hcomm.symm).app G ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map φ) hU.fromSpec).app G).symm ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso eGU.symm ≪≫
      pullback_tildeIso φ M
  let q' : PrimeSpectrum Γ(Y, V) := q
  let p' : PrimeSpectrum Γ(Z, U) := Spec.map φ q
  have hLHS : Subsingleton (((Scheme.Modules.pullback g).obj G).presheaf.stalk y) ↔
      Subsingleton (LocalizedModule q'.asIdeal.primeCompl ((ModuleCat.extendScalars φ.hom).obj M)) := by
    rw [← hq, ← subsingleton_stalk_pullback_openImmersion hV.fromSpec,
      subsingleton_stalk_of_iso e_pull q]
    exact subsingleton_tilde_stalk_iff ((ModuleCat.extendScalars φ.hom).obj M) q'
  have hRHS : Subsingleton (G.presheaf.stalk (g y)) ↔
      Subsingleton (LocalizedModule p'.asIdeal.primeCompl M) := by
    rw [← hp, ← subsingleton_stalk_pullback_openImmersion hU.fromSpec,
      ← subsingleton_stalk_of_iso eGU (Spec.map φ q)]
    exact subsingleton_tilde_stalk_iff M p'
  rw [hLHS, hRHS]
  let : Algebra Γ(Z, U) Γ(Y, V) := φ.hom.toAlgebra
  exact subsingleton_localized_extendScalars_iff (A := Γ(Z, U)) (B := Γ(Y, V)) (M := M) q'

/-! ### Section 4: Flatness of pushforward and base change -/

private lemma isPullback_baseChangeMap {X S : Scheme.{u}} (f : X ⟶ S) {T V : Over S}
    (h : T ⟶ V) :
    IsPullback (baseChangeMap f h) (pullback.snd f T.hom) (pullback.snd f V.hom) h.left := by
  have h1 : IsPullback (baseChangeMap f h ≫ pullback.fst f V.hom) (pullback.snd f T.hom) f
      (h.left ≫ V.hom) := by
    simpa only [baseChangeMap, pullback.lift_fst, Over.w h] using
      (IsPullback.of_hasPullback f T.hom)
  exact IsPullback.of_right h1 (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f V.hom)

private noncomputable def tensorBaseChangeEquiv
    (A B C M : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    letI : Algebra B (B ⊗[A] C) := Algebra.TensorProduct.includeLeftRingHom.toAlgebra
    letI : Module C ((B ⊗[A] C) ⊗[B] M) :=
      Module.compHom _ (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C)).toRingHom
    ((B ⊗[A] C) ⊗[B] M) ≃ₗ[C] (C ⊗[A] M) := by
  letI : Algebra B (B ⊗[A] C) := Algebra.TensorProduct.includeLeftRingHom.toAlgebra
  letI : Module C ((B ⊗[A] C) ⊗[B] M) :=
    Module.compHom _ (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C)).toRingHom
  let e1 : ((B ⊗[A] C) ⊗[B] M) ≃ₗ[B] (M ⊗[B] (B ⊗[A] C)) :=
    TensorProduct.comm B (B ⊗[A] C) M
  let e2 : (M ⊗[B] (B ⊗[A] C)) ≃ₗ[B] (M ⊗[A] C) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M C
  let e3 : (M ⊗[A] C) ≃ₗ[A] (C ⊗[A] M) :=
    TensorProduct.comm A M C
  let eAdd : ((B ⊗[A] C) ⊗[B] M) ≃+ (C ⊗[A] M) :=
    e1.toAddEquiv.trans (e2.toAddEquiv.trans e3.toAddEquiv)
  exact
    { eAdd with
      map_smul' := fun c x => by
        change eAdd (c • x) = c • eAdd x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul d m =>
          induction d using TensorProduct.induction_on with
          | zero => simp
          | tmul b c' =>
            change eAdd ((((1 : B) ⊗ₜ[A] c) * (b ⊗ₜ[A] c')) ⊗ₜ[B] m) =
              c • eAdd ((b ⊗ₜ[A] c') ⊗ₜ[B] m)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            have he : ∀ (b₀ : B) (c₀ : C) (m₀ : M),
                eAdd ((b₀ ⊗ₜ[A] c₀) ⊗ₜ[B] m₀) = c₀ ⊗ₜ[A] (b₀ • m₀) := fun b₀ c₀ m₀ => by
              change (TensorProduct.comm A M C)
                ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M C)
                  ((TensorProduct.comm B (B ⊗[A] C) M) ((b₀ ⊗ₜ[A] c₀) ⊗ₜ[B] m₀))) = _
              rw [TensorProduct.comm_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
                TensorProduct.comm_tmul]
            rw [he, he, TensorProduct.smul_tmul', smul_eq_mul]
          | add d₁ d₂ h₁ h₂ =>
            rw [TensorProduct.add_tmul, smul_add, map_add, map_add, smul_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ =>
          rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }

private noncomputable def affinePullbackOpenIso
    {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z}
    (hpb : IsPullback p₁ p₂ g₁ g₂)
    {W_Z : Z.Opens} (hZ : IsAffineOpen W_Z)
    {W_X : X.Opens} (hX : IsAffineOpen W_X) (hXZ : W_X ≤ g₁ ⁻¹ᵁ W_Z)
    {W_Y : Y.Opens} (hY : IsAffineOpen W_Y) (hYZ : W_Y ≤ g₂ ⁻¹ᵁ W_Z) :
    letI : Algebra Γ(Z, W_Z) Γ(X, W_X) := (g₁.appLE W_Z W_X hXZ).hom.toAlgebra
    letI : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := (g₂.appLE W_Z W_Y hYZ).hom.toAlgebra
    Spec (.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))) ≅ (p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y).toScheme := by
  letI : Algebra Γ(Z, W_Z) Γ(X, W_X) := (g₁.appLE W_Z W_X hXZ).hom.toAlgebra
  letI : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := (g₂.appLE W_Z W_Y hYZ).hom.toAlgebra
  let U : P.Opens := p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y
  let iL : Γ(X, W_X) ⟶ CommRingCat.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let iR : Γ(Y, W_Y) ⟶ CommRingCat.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y)) :=
    CommRingCat.ofHom (R := Γ(Y, W_Y)) (S := Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))
      (AlgHom.toRingHom Algebra.TensorProduct.includeRight)
  have hsq : (Spec.map iL ≫ hX.fromSpec) ≫ g₁ = (Spec.map iR ≫ hY.fromSpec) ≫ g₂ := by
    rw [Category.assoc, Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec g₁ hZ hX hXZ,
      ← IsAffineOpen.SpecMap_appLE_fromSpec g₂ hZ hY hYZ,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext a
    change (algebraMap Γ(Z, W_Z) Γ(X, W_X) a) ⊗ₜ[Γ(Z, W_Z)] (1 : Γ(Y, W_Y)) =
      (1 : Γ(X, W_X)) ⊗ₜ[Γ(Z, W_Z)] (algebraMap Γ(Z, W_Z) Γ(Y, W_Y) a)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  let ψ : Spec (.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))) ⟶ P :=
    hpb.lift (Spec.map iL ≫ hX.fromSpec) (Spec.map iR ≫ hY.fromSpec) hsq
  have hψ_fst : ψ ≫ p₁ = Spec.map iL ≫ hX.fromSpec := hpb.lift_fst _ _ _
  have hψ_snd : ψ ≫ p₂ = Spec.map iR ≫ hY.fromSpec := hpb.lift_snd _ _ _
  have hψ_range : Set.range ψ ⊆ Set.range U.ι := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    constructor
    · change (ψ ≫ p₁) q ∈ (W_X : Set X)
      rw [hψ_fst, ← hX.range_fromSpec]
      exact ⟨Spec.map iL q, rfl⟩
    · change (ψ ≫ p₂) q ∈ (W_Y : Set Y)
      rw [hψ_snd, ← hY.range_fromSpec]
      exact ⟨Spec.map iR q, rfl⟩
  let toU : Spec (.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι ψ hψ_range
  have hU_X : Set.range (U.ι ≫ p₁) ⊆ Set.range hX.fromSpec := by
    rintro _ ⟨u, rfl⟩
    rw [hX.range_fromSpec]
    exact u.2.1
  have hU_Y : Set.range (U.ι ≫ p₂) ⊆ Set.range hY.fromSpec := by
    rintro _ ⟨u, rfl⟩
    rw [hY.range_fromSpec]
    exact u.2.2
  let qX : U.toScheme ⟶ Spec Γ(X, W_X) := IsOpenImmersion.lift hX.fromSpec (U.ι ≫ p₁) hU_X
  let qY : U.toScheme ⟶ Spec Γ(Y, W_Y) := IsOpenImmersion.lift hY.fromSpec (U.ι ≫ p₂) hU_Y
  have hqXY : qX ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, W_Z) Γ(X, W_X))) =
      qY ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, W_Z) Γ(Y, W_Y))) := by
    rw [← cancel_mono hZ.fromSpec, Category.assoc, Category.assoc]
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, W_Z) Γ(X, W_X))) ≫ hZ.fromSpec =
        hX.fromSpec ≫ g₁ := IsAffineOpen.SpecMap_appLE_fromSpec g₁ hZ hX hXZ
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, W_Z) Γ(Y, W_Y))) ≫ hZ.fromSpec =
        hY.fromSpec ≫ g₂ := IsAffineOpen.SpecMap_appLE_fromSpec g₂ hZ hY hYZ
    rw [h1, h2, ← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hpb.w]
  let fromU : U.toScheme ⟶ Spec (.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))) :=
    pullback.lift qX qY hqXY ≫ (pullbackSpecIso Γ(Z, W_Z) Γ(X, W_X) Γ(Y, W_Y)).hom
  refine ⟨toU, fromU, ?_, ?_⟩
  · rw [← cancel_mono (pullbackSpecIso Γ(Z, W_Z) Γ(X, W_X) Γ(Y, W_Y)).inv, Category.id_comp]
    apply pullback.hom_ext
    · dsimp only [fromU]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst,
        pullbackSpecIso_inv_fst]
      rw [← cancel_mono hX.fromSpec, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, hψ_fst]
    · dsimp only [fromU]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd,
        pullbackSpecIso_inv_snd]
      rw [← cancel_mono hY.fromSpec, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, hψ_snd]; rfl
  · rw [← cancel_mono U.ι, Category.assoc, Category.id_comp, IsOpenImmersion.lift_fac]
    apply hpb.hom_ext
    · dsimp only [fromU]
      rw [Category.assoc, hψ_fst, Category.assoc,
        pullbackSpecIso_hom_fst_assoc, pullback.lift_fst_assoc, IsOpenImmersion.lift_fac]
    · dsimp only [fromU]
      rw [Category.assoc, hψ_snd, Category.assoc]
      erw [pullbackSpecIso_hom_snd_assoc]
      rw [pullback.lift_snd_assoc, IsOpenImmersion.lift_fac]


/-! ### Section 4: Preservation of `IsFlatOver` -/

private lemma flat_of_subsingleton {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N x y _
  exact Subsingleton.elim x y

private lemma flat_of_isLocalizedModule_base
    {R S M M' : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    (p : Submonoid S) (f : M →ₗ[S] M') [IsLocalizedModule p f]
    [Module.Flat R M] : Module.Flat R M' := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N
  have hinj : Function.Injective (N.subtype.lTensor M) :=
    Module.Flat.iff_lTensor_injectiveₛ.mp inferInstance N
  have hmap : Function.Injective
      (IsLocalizedModule.map p
        (TensorProduct.AlgebraTensorModule.rTensor R (N : Type u) f)
        (TensorProduct.AlgebraTensorModule.rTensor R P f)
        (TensorProduct.AlgebraTensorModule.lTensor S M N.subtype)) :=
    IsLocalizedModule.map_injective p _ _ _ hinj
  simpa [IsLocalizedModule.map_lTensor] using hmap

private lemma fromSpec_appIso_inv_eq {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W)
    (U : (Spec Γ(Y, W)).Opens) (hU : hW.fromSpec ''ᵁ U ≤ W) (r : Γ(Y, W)) :
    (hW.fromSpec.appIso U).inv
      ((Spec Γ(Y, W)).presheaf.map U.leTop.op ((Scheme.ΓSpecIso Γ(Y, W)).inv r)) =
      Y.presheaf.map (homOfLE hU).op r := by
  apply (ConcreteCategory.bijective_of_isIso (hW.fromSpec.appIso U).hom).1
  change ((hW.fromSpec.appIso U).inv ≫ (hW.fromSpec.appIso U).hom) _ = _
  rw [Iso.inv_hom_id]
  change ((Spec Γ(Y, W)).presheaf.map U.leTop.op) ((Scheme.ΓSpecIso Γ(Y, W)).inv r) =
    (Y.presheaf.map (homOfLE hU).op ≫ (hW.fromSpec.appIso U).hom) r
  have hU' : U ≤ hW.fromSpec ⁻¹ᵁ W := fun x hx => hU ⟨x, hx, rfl⟩
  have h1 : Y.presheaf.map (homOfLE hU).op ≫ (hW.fromSpec.appIso U).hom =
      hW.fromSpec.app W ≫ (Spec Γ(Y, W)).presheaf.map (homOfLE hU').op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rfl
  rw [h1]
  change ((Scheme.ΓSpecIso Γ(Y, W)).inv ≫ (Spec Γ(Y, W)).presheaf.map U.leTop.op) r =
    (hW.fromSpec.app W ≫ (Spec Γ(Y, W)).presheaf.map _) r
  rw [hW.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

private noncomputable def modulesSpecRestrictEquiv
    {Y : Scheme.{u}} (F : Y.Modules) {W : Y.Opens} (hW : IsAffineOpen W)
    (U : (Spec Γ(Y, W)).Opens) (V : Y.Opens) (hUV : hW.fromSpec ''ᵁ U = V) (hVW : V ≤ W)
    (M : Type u) [AddCommGroup M] [Module Γ(Y, W) M]
    (eM : M ≃+ Γ(F, V))
    (heM : ∀ (r : Γ(Y, W)) (x : M), eM (r • x) = (Y.presheaf.map (homOfLE hVW).op r) • eM x) :
    ((modulesSpecToSheaf.obj ((Scheme.Modules.restrictFunctor hW.fromSpec).obj F)).obj.obj
      (Opposite.op U)) ≃ₗ[Γ(Y, W)] M where
  toFun x := eM.symm (F.presheaf.map (eqToHom hUV.symm).op x)
  invFun x := F.presheaf.map (eqToHom hUV).op (eM x)
  left_inv x := by
    simp only [AddEquiv.apply_symm_apply]
    change (F.presheaf.map (eqToHom hUV.symm).op ≫ F.presheaf.map (eqToHom hUV).op) x = x
    rw [← Functor.map_comp]; simp; rfl
  right_inv x := by
    apply eM.injective
    simp only [AddEquiv.apply_symm_apply]
    change (F.presheaf.map (eqToHom hUV).op ≫ F.presheaf.map (eqToHom hUV.symm).op) (eM x) = eM x
    rw [← Functor.map_comp]; simp
  map_add' x y := by
    let x' : Γ(F, hW.fromSpec ''ᵁ U) := x
    let y' : Γ(F, hW.fromSpec ''ᵁ U) := y
    exact (congr_arg eM.symm (map_add (F.presheaf.map (eqToHom hUV.symm).op).hom x' y')).trans
      (map_add eM.symm _ _)
  map_smul' r x := by
    apply eM.injective
    simp only [RingHom.id_apply, heM, AddEquiv.apply_symm_apply]
    let x' : Γ(F, hW.fromSpec ''ᵁ U) := x
    change F.presheaf.map (eqToHom hUV.symm).op
      ((hW.fromSpec.appIso U).inv
        ((Spec Γ(Y, W)).presheaf.map U.leTop.op ((Scheme.ΓSpecIso Γ(Y, W)).inv r)) • x') =
      (Y.presheaf.map (homOfLE hVW).op r) • F.presheaf.map (eqToHom hUV.symm).op x'
    have hle : hW.fromSpec ''ᵁ U ≤ W := by rw [hUV]; exact hVW
    rw [fromSpec_appIso_inv_eq hW U hle r]
    have hsmul := F.val.map_smul (eqToHom hUV.symm).op (Y.presheaf.map (homOfLE hle).op r) x'
    refine hsmul.trans ?_
    congr 1
    change (Y.presheaf.map (homOfLE hle).op ≫ Y.presheaf.map (eqToHom hUV.symm).op) r = _
    rw [← Functor.map_comp]; rfl

private lemma isLocalizedModule_away_of_isQuasicoherent
    {Y : Scheme.{u}} (F : Y.Modules) [F.IsQuasicoherent]
    (W : Y.Opens) (hW : IsAffineOpen W) (s : Γ(Y, W))
    (M_bas : Type u) [AddCommGroup M_bas] [Module Γ(Y, W) M_bas]
    (e_bas : M_bas ≃+ Γ(F, Y.basicOpen s))
    (he_smul : ∀ (r : Γ(Y, W)) (x : M_bas),
      e_bas (r • x) = (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op r) • e_bas x)
    (res : Γ(F, W) →ₗ[Γ(Y, W)] M_bas)
    (hres : ∀ x, e_bas (res x) = F.presheaf.map (homOfLE (Y.basicOpen_le s)).op x) :
    IsLocalizedModule (Submonoid.powers s) res := by
  let FW : (Spec Γ(Y, W)).Modules := (Scheme.Modules.restrictFunctor hW.fromSpec).obj F
  have : FW.IsQuasicoherent := inferInstance
  have : IsIso FW.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent FW
  have hLocS := ((isIso_fromTildeΓ_iff_isLocalizing FW).mp inferInstance) s
  have htop : hW.fromSpec ''ᵁ ⊤ = W := by ext x; simp
  have hbas : hW.fromSpec ''ᵁ PrimeSpectrum.basicOpen s = Y.basicOpen s :=
    hW.fromSpec_image_basicOpen s
  let eTop := modulesSpecRestrictEquiv F hW ⊤ W htop le_rfl Γ(F, W) (AddEquiv.refl _)
    (fun r x => by
      change r • x = (Y.presheaf.map (𝟙 (Opposite.op W)) r) • x
      rw [CategoryTheory.Functor.map_id]; rfl)
  let eBas := modulesSpecRestrictEquiv F hW (PrimeSpectrum.basicOpen s) (Y.basicOpen s)
    hbas (Y.basicOpen_le s) M_bas e_bas he_smul
  have hcomp : ∀ x, res (eTop x) =
      eBas (((modulesSpecToSheaf.obj FW).obj.map (PrimeSpectrum.basicOpen s).leTop.op).hom x) := by
    intro x
    apply e_bas.injective
    have heTop : ∀ z, eTop z = F.presheaf.map (eqToHom htop.symm).op z := fun _ => rfl
    have heBas : ∀ z, eBas z = e_bas.symm (F.presheaf.map (eqToHom hbas.symm).op z) := fun _ => rfl
    rw [heTop, heBas, hres, e_bas.apply_symm_apply]
    change (F.presheaf.map (eqToHom htop.symm).op ≫ F.presheaf.map (homOfLE (Y.basicOpen_le s)).op) x =
      (F.presheaf.map _ ≫ F.presheaf.map (eqToHom hbas.symm).op) x
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congr_arg (fun φ => F.presheaf.map φ x) (Subsingleton.elim _ _)
  refine ⟨fun u => ?_, fun y => ?_, fun {x₁ x₂} hx => ?_⟩
  · have hu := hLocS.map_units u
    rw [Module.End.isUnit_iff] at hu ⊢
    refine ⟨fun y₁ y₂ hy => ?_, fun y => ?_⟩
    · apply eBas.symm.injective
      apply hu.1
      change u.1 • eBas.symm y₁ = u.1 • eBas.symm y₂
      rw [← map_smul, ← map_smul]
      exact congr_arg eBas.symm hy
    · obtain ⟨z, hz⟩ := hu.2 (eBas.symm y)
      refine ⟨eBas z, ?_⟩
      change u.1 • eBas z = y
      rw [← map_smul]
      exact (congr_arg eBas hz).trans (eBas.apply_symm_apply y)
  · obtain ⟨⟨x, u⟩, hxu⟩ := hLocS.surj (eBas.symm y)
    refine ⟨⟨eTop x, u⟩, ?_⟩
    dsimp only
    rw [hcomp x]
    have h1 : eBas (u.1 • eBas.symm y) = eBas (((modulesSpecToSheaf.obj FW).obj.map (PrimeSpectrum.basicOpen s).leTop.op).hom x) :=
      congr_arg eBas hxu
    rw [map_smul, eBas.apply_symm_apply] at h1
    exact h1
  · have hx' : ((modulesSpecToSheaf.obj FW).obj.map (PrimeSpectrum.basicOpen s).leTop.op).hom
        (eTop.symm x₁) =
        ((modulesSpecToSheaf.obj FW).obj.map (PrimeSpectrum.basicOpen s).leTop.op).hom
        (eTop.symm x₂) := by
      apply eBas.injective
      rw [← hcomp, ← hcomp, eTop.apply_symm_apply, eTop.apply_symm_apply]
      exact hx
    obtain ⟨c, hc⟩ := hLocS.exists_of_eq hx'
    refine ⟨c, ?_⟩
    have hc' : eTop (c.1 • eTop.symm x₁) = eTop (c.1 • eTop.symm x₂) := congr_arg eTop hc
    rw [map_smul, map_smul, eTop.apply_symm_apply, eTop.apply_symm_apply] at hc'
    exact hc'

private lemma isFlatOver_of_basicOpen_cover {Y S' : Scheme.{u}} (g : Y ⟶ S') (F : Y.Modules)
    [F.IsQuasicoherent]
    (hcov : ∀ (V : S'.Opens) (W : Y.Opens) (_ : IsAffineOpen V) (_ : IsAffineOpen W)
      (hWV : W ≤ g ⁻¹ᵁ V) (y : Y), y ∈ W →
      ∃ s : Γ(Y, W), y ∈ Y.basicOpen s ∧
        @Module.Flat Γ(S', V) Γ(F, Y.basicOpen s) _ _
          (Module.compHom Γ(F, Y.basicOpen s)
            (g.appLE V (Y.basicOpen s) ((Y.basicOpen_le s).trans hWV)).hom)) :
    IsFlatOver g F := by
  intro V W hV hW hWV
  let : Algebra Γ(S', V) Γ(Y, W) := (g.appLE V W hWV).hom.toAlgebra
  let : Module Γ(S', V) Γ(F, W) := Module.compHom Γ(F, W) (g.appLE V W hWV).hom
  have : IsScalarTower Γ(S', V) Γ(Y, W) Γ(F, W) :=
    ⟨fun r a m => by
      change ((g.appLE V W hWV).hom r * a) • m = (g.appLE V W hWV).hom r • (a • m)
      exact mul_smul _ _ _⟩
  let S_cov : Set Γ(Y, W) :=
    { s : Γ(Y, W) | @Module.Flat Γ(S', V) Γ(F, Y.basicOpen s) _ _
      (Module.compHom Γ(F, Y.basicOpen s)
        (g.appLE V (Y.basicOpen s) ((Y.basicOpen_le s).trans hWV)).hom) }
  have hspan : Ideal.span S_cov = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span S_cov) hne
    let p : PrimeSpectrum Γ(Y, W) := ⟨m, hm_max.isPrime⟩
    let y : Y := hW.fromSpec p
    have hyW : y ∈ W := by
      change y ∈ (W : Set Y)
      rw [← hW.range_fromSpec]; exact ⟨p, rfl⟩
    obtain ⟨s, hys, hflat_s⟩ := hcov V W hV hW hWV y hyW
    have hs_mem : s ∈ m := hle (Ideal.subset_span hflat_s)
    have hys' : p ∈ hW.fromSpec ⁻¹ᵁ Y.basicOpen s := hys
    rw [hW.fromSpec_preimage_basicOpen] at hys'
    exact hys' hs_mem
  let Mₛ : ∀ s : S_cov, Type u := fun s => Γ(F, Y.basicOpen s.1)
  let : ∀ s : S_cov, AddCommMonoid (Mₛ s) := fun _ => inferInstance
  let : ∀ s : S_cov, Module Γ(S', V) (Mₛ s) := fun s =>
    Module.compHom Γ(F, Y.basicOpen s.1)
      (g.appLE V (Y.basicOpen s.1) ((Y.basicOpen_le s.1).trans hWV)).hom
  let : ∀ s : S_cov, Module Γ(Y, W) (Mₛ s) := fun s =>
    Module.compHom Γ(F, Y.basicOpen s.1) (Y.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op).hom
  have : ∀ s : S_cov, IsScalarTower Γ(S', V) Γ(Y, W) (Mₛ s) := fun s =>
    ⟨fun r a x => by
      change (Y.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op ((g.appLE V W hWV).hom r * a)) • x =
        (g.appLE V (Y.basicOpen s.1) ((Y.basicOpen_le s.1).trans hWV)).hom r •
          (Y.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op a • x)
      rw [map_mul, mul_smul]
      congr 1
      change (g.appLE V W hWV ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op) r = _
      rw [Scheme.Hom.appLE_map]⟩
  let gmap : ∀ s : S_cov, Γ(F, W) →ₗ[Γ(Y, W)] Mₛ s := fun s =>
    { toFun := fun x => F.presheaf.map (homOfLE (Y.basicOpen_le s.1)).op x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x =>
        F.val.map_smul (homOfLE (Y.basicOpen_le s.1)).op r x }
  have : ∀ s : S_cov, IsLocalizedModule.Away s.1 (gmap s) := fun s =>
    isLocalizedModule_away_of_isQuasicoherent F W hW s.1 (Mₛ s) (AddEquiv.refl _)
      (fun _ _ => rfl) (gmap s) (fun _ => rfl)
  exact Module.flat_of_isLocalized_span (R := Γ(S', V)) (S := Γ(Y, W)) (M := Γ(F, W))
    S_cov hspan Mₛ gmap (fun s => s.2)


private lemma isFlatOver_pushforward_of_closed_support
    {U' Y S' : Scheme.{u}} (ι' : U' ⟶ Y) [IsOpenImmersion ι'] (g : Y ⟶ S')
    (F : U'.Modules) [((Scheme.Modules.pushforward ι').obj F).IsQuasicoherent]
    (hclosed : IsClosed (ι' '' moduleSupport F))
    (hflat : IsFlatOver (ι' ≫ g) F) :
    IsFlatOver g ((Scheme.Modules.pushforward ι').obj F) := by
  apply isFlatOver_of_basicOpen_cover g ((Scheme.Modules.pushforward ι').obj F)
  intro V W hV hW hWV y hyW
  by_cases hyU : y ∈ ι'.opensRange
  · obtain ⟨s, hs_le, hys⟩ := hW.exists_basicOpen_le ⟨y, hyU⟩ hyW
    refine ⟨s, hys, ?_⟩
    have hBs_aff : IsAffineOpen (Y.basicOpen s) := hW.basicOpen s
    have hBs_range : (Y.basicOpen s : Set Y) ⊆ Set.range ι' := hs_le
    have hpre_aff : IsAffineOpen (ι' ⁻¹ᵁ Y.basicOpen s) := by
      have himg : ι' ''ᵁ (ι' ⁻¹ᵁ Y.basicOpen s) = Y.basicOpen s := by
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hz
          obtain ⟨u, rfl⟩ := hBs_range hz
          exact ⟨u, hz, rfl⟩
      rw [← himg] at hBs_aff
      exact (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion ι').mp hBs_aff
    have hpre_le : ι' ⁻¹ᵁ Y.basicOpen s ≤ (ι' ≫ g) ⁻¹ᵁ V := fun u hu => hWV (Y.basicOpen_le s hu)
    have hFlatF := hflat V (ι' ⁻¹ᵁ Y.basicOpen s) hV hpre_aff hpre_le
    let : Module Γ(S', V) Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) :=
      Module.compHom Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) ((ι' ≫ g).appLE V (ι' ⁻¹ᵁ Y.basicOpen s) hpre_le).hom
    let : Module Γ(S', V) Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s) :=
      Module.compHom Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s)
        (g.appLE V (Y.basicOpen s) ((Y.basicOpen_le s).trans hWV)).hom
    let eLin : Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s) ≃ₗ[Γ(S', V)]
        Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => by
          let x' : Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) := x
          change (ι'.app (Y.basicOpen s) (g.appLE V (Y.basicOpen s) _ r)) • x' =
            ((ι' ≫ g).appLE V (ι' ⁻¹ᵁ Y.basicOpen s) hpre_le r) • x'
          congr 1
          change (g.appLE V (Y.basicOpen s) _ ≫ ι'.app (Y.basicOpen s)) r = _
          simp [Scheme.Hom.appLE, Scheme.Hom.comp_app] }
    exact Module.Flat.of_linearEquiv eLin
  · have hyZ : y ∈ (ι' '' moduleSupport F)ᶜ := by
      intro ⟨u, _, hu⟩
      exact hyU ⟨u, hu⟩
    let WZ : Y.Opens := ⟨(ι' '' moduleSupport F)ᶜ, hclosed.isOpen_compl⟩
    obtain ⟨s, hs_le, hys⟩ := hW.exists_basicOpen_le (V := WZ) ⟨y, hyZ⟩ hyW
    refine ⟨s, hys, ?_⟩
    let : Module Γ(S', V) Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s) :=
      Module.compHom Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s)
        (g.appLE V (Y.basicOpen s) ((Y.basicOpen_le s).trans hWV)).hom
    have hsub : Subsingleton Γ((Scheme.Modules.pushforward ι').obj F, Y.basicOpen s) := by
      refine ⟨fun x₁ x₂ => ?_⟩
      let x₁' : Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) := x₁
      let x₂' : Γ(F, ι' ⁻¹ᵁ Y.basicOpen s) := x₂
      change x₁' = x₂'
      apply TopCat.Presheaf.IsSheaf.section_ext (F := F.presheaf) F.isSheaf
      intro u hu
      have hnot : u ∉ moduleSupport F := by
        intro hmem
        exact hs_le hu ⟨u, hmem, rfl⟩
      simp only [moduleSupport, Set.mem_ofPred_eq, not_not] at hnot
      have hgerms : F.presheaf.germ (ι' ⁻¹ᵁ Y.basicOpen s) u hu x₁' =
          F.presheaf.germ (ι' ⁻¹ᵁ Y.basicOpen s) u hu x₂' := @Subsingleton.elim _ hnot _ _
      obtain ⟨U₀, huU₀, hU₀_le, _, hEq⟩ := TopCat.Presheaf.germ_eq _ _ _ _ _ _ hgerms
      exact ⟨U₀, hU₀_le.le, huU₀, hEq⟩
    exact flat_of_subsingleton


private noncomputable def moduleCatIsoToRestrictEquiv {C D : Type u} [CommRing C] [CommRing D]
    (iR : C →+* D) {M₁ M₂ : ModuleCat.{u} D} (e : M₁ ≅ M₂) :
    @LinearEquiv C C _ _ (RingHom.id C) (RingHom.id C) _ _ M₁ M₂ _ _
      (Module.compHom M₁ iR) (Module.compHom M₂ iR) := by
  let : Module C M₁ := Module.compHom M₁ iR
  let : Module C M₂ := Module.compHom M₂ iR
  exact
    { toFun := fun x => e.hom.hom x
      invFun := fun x => e.inv.hom x
      left_inv := fun x => by
        change (e.hom ≫ e.inv).hom x = x; rw [e.hom_inv_id]; rfl
      right_inv := fun x => by
        change (e.inv ≫ e.hom).hom x = x; rw [e.inv_hom_id]; rfl
      map_add' := fun x₁ x₂ => map_add e.hom.hom x₁ x₂
      map_smul' := fun c x => e.hom.hom.map_smul (iR c) x }

private noncomputable def extendScalarsBaseChangeEquiv (A B C : Type u) [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] (M : ModuleCat.{u} B)
    [Module A M] [IsScalarTower A B M] :
    @LinearEquiv C C _ _ (RingHom.id C) (RingHom.id C) _ _
      ((ModuleCat.extendScalars (R := B) (S := B ⊗[A] C)
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] C)).obj M)
      (C ⊗[A] M) _ _
      (Module.compHom _ (AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C))))
      inferInstance := by
  let D := B ⊗[A] C
  let iL : B →+* D := Algebra.TensorProduct.includeLeftRingHom
  let iR : C →+* D := AlgHom.toRingHom Algebra.TensorProduct.includeRight
  let eD : ((ModuleCat.restrictScalars iL).obj (ModuleCat.of D D)) ≃ₗ[B] D :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun b d => by
        let d' : D := d
        change iL b * d' = b • d'
        rw [Algebra.smul_def]; rfl }
  let eT : TensorProduct B ((ModuleCat.restrictScalars iL).obj (ModuleCat.of D D)) M ≃ₗ[B] (D ⊗[B] M) :=
    TensorProduct.congr eD (LinearEquiv.refl B M)
  let : Module C ((ModuleCat.extendScalars iL).obj M) := Module.compHom _ iR
  let : Module C (D ⊗[B] M) := Module.compHom (D ⊗[B] M) iR
  let eC : ((ModuleCat.extendScalars iL).obj M) ≃ₗ[C] (D ⊗[B] M) :=
    { toFun := fun x => eT x
      invFun := fun x => eT.symm x
      left_inv := fun x => eT.left_inv x
      right_inv := fun x => eT.right_inv x
      map_add' := fun x₁ x₂ => eT.map_add x₁ x₂
      map_smul' := fun c x => by
        change eT ((iR c : D) • x) = (iR c : D) • eT x
        let toExt : TensorProduct B ((ModuleCat.restrictScalars iL).obj (ModuleCat.of D D)) M →
            (ModuleCat.extendScalars iL).obj M := id
        refine TensorProduct.induction_on
          (motive := fun y => eT ((iR c : D) • toExt y) = (iR c : D) • eT y) x
          (by
            change eT ((iR c : D) • (0 : (ModuleCat.extendScalars iL).obj M)) = (iR c : D) • eT 0
            rw [smul_zero]; change eT 0 = (iR c : D) • eT 0; rw [map_zero, smul_zero])
          (fun d m => by
            let d' : D := d
            change eT (((iR c * d' : D) : (ModuleCat.restrictScalars iL).obj (ModuleCat.of D D)) ⊗ₜ[B] m) =
              (iR c : D) • eT (d ⊗ₜ[B] m)
            simp only [eT, TensorProduct.congr_tmul, LinearEquiv.refl_apply, eD]
            change (iR c * d') ⊗ₜ[B] m = (iR c * d') ⊗ₜ[B] m
            rfl)
          (fun x₁ x₂ h₁ h₂ => by
            change eT ((iR c : D) • (toExt x₁ + toExt x₂)) = (iR c : D) • eT (x₁ + x₂)
            rw [smul_add]; erw [eT.map_add, h₁, h₂, eT.map_add, smul_add]) }
  exact eC.trans (tensorBaseChangeEquiv A B C M)

set_option maxHeartbeats 800000 in
private lemma flat_pullback_affineOpen
    {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z}
    (hpb : IsPullback p₁ p₂ g₁ g₂)
    (G : X.Modules) [G.IsQuasicoherent]
    {W_Z : Z.Opens} {W_X : X.Opens} {W_Y : Y.Opens}
    (hZ : IsAffineOpen W_Z) (hX : IsAffineOpen W_X) (hXZ : W_X ≤ g₁ ⁻¹ᵁ W_Z)
    (hY : IsAffineOpen W_Y) (hYZ : W_Y ≤ g₂ ⁻¹ᵁ W_Z)
    (hflat_GWX : @Module.Flat Γ(Z, W_Z) Γ(G, W_X) _ _
      (Module.compHom Γ(G, W_X) (g₁.appLE W_Z W_X hXZ).hom)) :
    @Module.Flat Γ(Y, W_Y) Γ((Scheme.Modules.pullback p₁).obj G, p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y) _ _
      (Module.compHom _ (p₂.appLE W_Y (p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y) (fun _ hp => hp.2)).hom) := by
  let F : P.Modules := (Scheme.Modules.pullback p₁).obj G
  let U : P.Opens := p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y
  let : Algebra Γ(Z, W_Z) Γ(X, W_X) := (g₁.appLE W_Z W_X hXZ).hom.toAlgebra
  let : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := (g₂.appLE W_Z W_Y hYZ).hom.toAlgebra
  let D := CommRingCat.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))
  let iL : Γ(X, W_X) ⟶ D := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let iR : Γ(Y, W_Y) ⟶ D :=
    CommRingCat.ofHom (R := Γ(Y, W_Y)) (S := Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))
      (AlgHom.toRingHom Algebra.TensorProduct.includeRight)
  let eU : Spec D ≅ U.toScheme := affinePullbackOpenIso hpb hZ hX hXZ hY hYZ
  let ψ : Spec D ⟶ P := eU.hom ≫ U.ι
  have hψ_open : IsOpenImmersion ψ := inferInstance
  have hψ_range : Set.range ψ = (U : Set P) := by
    rw [← Scheme.Opens.range_ι U]
    ext p
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨eU.hom q, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨eU.inv u, by
        change U.ι ((eU.inv ≫ eU.hom) u) = U.ι u; rw [eU.inv_hom_id]; rfl⟩
  have hψ_fst : ψ ≫ p₁ = Spec.map iL ≫ hX.fromSpec := by
    dsimp only [ψ, eU, U, affinePullbackOpenIso]
    erw [IsOpenImmersion.lift_fac, hpb.lift_fst]
  have hψ_snd : ψ ≫ p₂ = Spec.map iR ≫ hY.fromSpec := by
    dsimp only [ψ, eU, U, affinePullbackOpenIso]
    erw [IsOpenImmersion.lift_fac, hpb.lift_snd]
  let : Module Γ(Y, W_Y) Γ(F, U) := Module.compHom Γ(F, U) (p₂.appLE W_Y U (fun _ hp => hp.2)).hom
  let GX : (Spec Γ(X, W_X)).Modules := (Scheme.Modules.restrictFunctor hX.fromSpec).obj G
  have : GX.IsQuasicoherent := inferInstance
  have : IsIso GX.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent GX
  let MX : ModuleCat.{u} Γ(X, W_X) := moduleSpecΓFunctor.obj GX
  have htopX : hX.fromSpec ''ᵁ ⊤ = W_X := by ext z; simp
  let eMX : MX ≃ₗ[Γ(X, W_X)] Γ(G, W_X) :=
    modulesSpecRestrictEquiv G hX ⊤ W_X htopX le_rfl Γ(G, W_X) (AddEquiv.refl _)
      (fun r' x' => by
        change r' • x' = (X.presheaf.map (𝟙 (Opposite.op W_X)) r') • x'
        rw [CategoryTheory.Functor.map_id]; rfl)
  let : Module Γ(Z, W_Z) Γ(G, W_X) := Module.compHom Γ(G, W_X) (g₁.appLE W_Z W_X hXZ).hom
  have : IsScalarTower Γ(Z, W_Z) Γ(X, W_X) Γ(G, W_X) :=
    ⟨fun a₀ b₀ m₀ => by
      change ((g₁.appLE W_Z W_X hXZ).hom a₀ * b₀) • m₀ =
        (g₁.appLE W_Z W_X hXZ).hom a₀ • (b₀ • m₀)
      exact mul_smul _ _ _⟩
  let : Module Γ(Z, W_Z) MX := Module.compHom MX (g₁.appLE W_Z W_X hXZ).hom
  have : IsScalarTower Γ(Z, W_Z) Γ(X, W_X) MX :=
    ⟨fun a₀ b₀ m₀ => by
      change ((g₁.appLE W_Z W_X hXZ).hom a₀ * b₀) • m₀ =
        (g₁.appLE W_Z W_X hXZ).hom a₀ • (b₀ • m₀)
      exact mul_smul _ _ _⟩
  have hFlat_MX : Module.Flat Γ(Z, W_Z) MX :=
    Module.Flat.of_linearEquiv (eMX.restrictScalars Γ(Z, W_Z))
  have hFlat_base : Module.Flat Γ(Y, W_Y) (Γ(Y, W_Y) ⊗[Γ(Z, W_Z)] MX) := inferInstance
  let Fψ : (Spec D).Modules := (Scheme.Modules.restrictFunctor ψ).obj F
  let eFU : Fψ ≅
      tilde ((ModuleCat.extendScalars iL.hom).obj MX) :=
    (Scheme.Modules.restrictFunctorIsoPullback ψ).app F ≪≫
      (Scheme.Modules.pullbackComp ψ p₁).app G ≪≫
      (Scheme.Modules.pullbackCongr hψ_fst).app G ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map iL) hX.fromSpec).app G).symm ≪≫
      (Scheme.Modules.pullback (Spec.map iL)).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback hX.fromSpec).app G).symm ≪≫
          (asIso GX.fromTildeΓ).symm) ≪≫
      pullback_tildeIso iL MX
  let Mψ : ModuleCat.{u} D := moduleSpecΓFunctor.obj Fψ
  let eΓD : Mψ ≅
      (ModuleCat.extendScalars iL.hom).obj MX :=
    moduleSpecΓFunctor.mapIso eFU ≪≫
      ((tilde.toTildeΓNatIso (R := D)).app ((ModuleCat.extendScalars iL.hom).obj MX)).symm
  have htopψ : ψ ''ᵁ ⊤ = U := by
    ext p
    simp [hψ_range]
  have hring_ψ (c : Γ(Y, W_Y)) :
      (ψ.appIso ⊤).inv ((Scheme.ΓSpecIso D).inv (iR c)) =
        P.presheaf.map (eqToHom htopψ).op (p₂.appLE W_Y U (fun _ hp => hp.2) c) := by
    apply (ConcreteCategory.bijective_of_isIso (ψ.appIso ⊤).hom).1
    change ((ψ.appIso ⊤).inv ≫ (ψ.appIso ⊤).hom) _ = _
    rw [Iso.inv_hom_id]
    change (Scheme.ΓSpecIso D).inv (iR c) =
      (P.presheaf.map (eqToHom htopψ).op ≫ (ψ.appIso ⊤).hom) (p₂.appLE W_Y U (fun _ hp => hp.2) c)
    have htop_le : (⊤ : (Spec D).Opens) ≤ ψ ⁻¹ᵁ U := fun q _ => by
      change ψ q ∈ (U : Set P); rw [← hψ_range]; exact ⟨q, rfl⟩
    have h1 : P.presheaf.map (eqToHom htopψ).op ≫ (ψ.appIso ⊤).hom =
        ψ.appLE U ⊤ htop_le := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rw [h1]
    change ((Scheme.ΓSpecIso D).inv ≫ (Spec D).presheaf.map (𝟙 _)) (iR c) =
      (p₂.appLE W_Y U (fun _ hp => hp.2) ≫ ψ.appLE U ⊤ htop_le) c
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have hcomp_app : p₂.appLE W_Y U (fun _ hp => hp.2) ≫ ψ.appLE U ⊤ htop_le =
        hY.fromSpec.appLE W_Y ⊤ (by
          intro q _; change hY.fromSpec q ∈ (W_Y : Set Y); rw [← hY.range_fromSpec]; exact ⟨q, rfl⟩) ≫
        (Spec.map iR).appLE ⊤ ⊤ (fun _ _ => trivial) := by
      have ha1 := Scheme.Hom.appLE_comp_appLE ψ p₂ W_Y U ⊤ (fun _ hp => hp.2) htop_le
      have ha2 := Scheme.Hom.appLE_comp_appLE (Spec.map iR) hY.fromSpec W_Y ⊤ ⊤ (by
        intro q _; change hY.fromSpec q ∈ (W_Y : Set Y); rw [← hY.range_fromSpec]; exact ⟨q, rfl⟩)
        (fun _ _ => trivial)
      rw [ha1, ha2]
      have hfg : ∀ {f g : Spec D ⟶ Y} (h : f = g)
          (h1 : (⊤ : (Spec D).Opens) ≤ f ⁻¹ᵁ W_Y) (h2 : (⊤ : (Spec D).Opens) ≤ g ⁻¹ᵁ W_Y),
          f.appLE W_Y ⊤ h1 = g.appLE W_Y ⊤ h2 := by
        rintro f _ rfl h1 h2; rfl
      exact hfg hψ_snd _ _
    rw [hcomp_app]
    have h2 : hY.fromSpec.appLE W_Y ⊤ (by
          intro q _; change hY.fromSpec q ∈ (W_Y : Set Y); rw [← hY.range_fromSpec]; exact ⟨q, rfl⟩) ≫
        (Spec.map iR).appLE ⊤ ⊤ (by intro q _; trivial) =
        iR ≫ (Scheme.ΓSpecIso D).inv := by
      simp only [Scheme.Hom.appLE, Category.assoc]
      rw [hY.fromSpec_app_self, Category.assoc]
      rw [← Category.assoc ((Spec Γ(Y, W_Y)).presheaf.map _), ← Functor.map_comp]
      have hid : (Spec Γ(Y, W_Y)).presheaf.map
          ((eqToHom (by simp : hY.fromSpec ⁻¹ᵁ W_Y = ⊤)).op ≫
            (homOfLE (by intro q _; change hY.fromSpec q ∈ (W_Y : Set Y); rw [← hY.range_fromSpec]; exact ⟨q, rfl⟩) :
              (⊤ : (Spec Γ(Y, W_Y)).Opens) ⟶ hY.fromSpec ⁻¹ᵁ W_Y).op) = 𝟙 _ := by
        convert (Spec Γ(Y, W_Y)).presheaf.map_id (Opposite.op ⊤); exact Subsingleton.elim _ _
      rw [hid, Category.id_comp]
      have happTop : (Spec.map iR).app ⊤ ≫ (Spec D).presheaf.map
          (homOfLE (by intro _ _; trivial : (⊤ : (Spec D).Opens) ≤ (Spec.map iR) ⁻¹ᵁ ⊤)).op =
          (Spec.map iR).appTop :=
        (congr_arg ((Spec.map iR).app ⊤ ≫ ·)
          ((Spec D).presheaf.map_id (Opposite.op (⊤ : (Spec D).Opens)))).trans
          (Category.comp_id _)
      erw [happTop]
      exact (Scheme.ΓSpecIso_inv_naturality iR).symm
    change (iR ≫ (Scheme.ΓSpecIso D).inv) c = _
    rw [h2]

  let : Module Γ(Y, W_Y) (Mψ) :=
    Module.compHom (Mψ) iR.hom
  let eFU_U : Γ(F, U) ≃ₗ[Γ(Y, W_Y)]
      Mψ :=
    { toFun := fun x => F.presheaf.map (eqToHom htopψ).op x
      invFun := fun x => F.presheaf.map (eqToHom htopψ.symm).op x
      left_inv := fun x => by
        change (F.presheaf.map (eqToHom htopψ).op ≫ F.presheaf.map (eqToHom htopψ.symm).op) x = x
        rw [← Functor.map_comp]; simp
      right_inv := fun x => by
        change (F.presheaf.map (eqToHom htopψ.symm).op ≫ F.presheaf.map (eqToHom htopψ).op) x = x
        rw [← Functor.map_comp]; simp; rfl
      map_add' := fun x₁ x₂ => map_add _ x₁ x₂
      map_smul' := fun c x => by
        change F.presheaf.map (eqToHom htopψ).op (p₂.appLE W_Y U (fun _ hp => hp.2) c • x) =
          (ψ.appIso ⊤).inv ((Spec D).presheaf.map (𝟙 _) ((Scheme.ΓSpecIso D).inv (iR c))) •
            F.presheaf.map (eqToHom htopψ).op x
        rw [CategoryTheory.Functor.map_id]
        simp only [CommRingCat.hom_id, RingHom.id_apply]
        refine (F.val.map_smul (eqToHom htopψ).op (p₂.appLE W_Y U (fun _ hp => hp.2) c) x).trans ?_
        rw [hring_ψ c]; rfl }
  let : Module Γ(Y, W_Y) ((ModuleCat.extendScalars iL.hom).obj MX) :=
    Module.compHom ((ModuleCat.extendScalars iL.hom).obj MX) iR.hom
  let eΓD_C : Mψ ≃ₗ[Γ(Y, W_Y)] ((ModuleCat.extendScalars iL.hom).obj MX) :=
    moduleCatIsoToRestrictEquiv iR.hom eΓD
  have hFlat_ext : Module.Flat Γ(Y, W_Y) ((ModuleCat.extendScalars iL.hom).obj MX) :=
    Module.Flat.of_linearEquiv (extendScalarsBaseChangeEquiv Γ(Z, W_Z) Γ(X, W_X) Γ(Y, W_Y) MX)
  have hFlat_ΓD : Module.Flat Γ(Y, W_Y) Mψ :=
    Module.Flat.of_linearEquiv eΓD_C
  exact Module.Flat.of_linearEquiv eFU_U

private lemma isFlatOver_pullback
    {P X Y Z : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {g₁ : X ⟶ Z} {g₂ : Y ⟶ Z}
    (hpb : IsPullback p₁ p₂ g₁ g₂)
    (G : X.Modules) [G.IsQuasicoherent] [((Scheme.Modules.pullback p₁).obj G).IsQuasicoherent]
    (hflat : IsFlatOver g₁ G) :
    IsFlatOver p₂ ((Scheme.Modules.pullback p₁).obj G) := by
  let F : P.Modules := (Scheme.Modules.pullback p₁).obj G
  apply isFlatOver_of_basicOpen_cover p₂ F
  intro V_Y W_P hVY hWP hWV y hyW
  have hyVY : p₂ y ∈ V_Y := hWV hyW
  obtain ⟨W_Z, hZ, hzZ, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Z.Opens)) (x := g₂ (p₂ y)) trivial
  have hxZ : p₁ y ∈ g₁ ⁻¹ᵁ W_Z := by
    change g₁ (p₁ y) ∈ W_Z
    have hcomm : g₁ (p₁ y) = g₂ (p₂ y) := congr_fun (congr_arg (fun f : P ⟶ Z => (f : P → Z)) hpb.w) y
    rw [hcomm]; exact hzZ
  obtain ⟨W_X, hX, hxX, hXZ⟩ := exists_isAffineOpen_mem_and_subset hxZ
  have htZ : p₂ y ∈ g₂ ⁻¹ᵁ W_Z := hzZ
  obtain ⟨r, hYr_le, htr⟩ := hVY.exists_basicOpen_le ⟨p₂ y, htZ⟩ hyVY
  let W_Y : Y.Opens := Y.basicOpen r
  have hY : IsAffineOpen W_Y := hVY.basicOpen r
  have hYZ : W_Y ≤ g₂ ⁻¹ᵁ W_Z := hYr_le
  have hWY_le : W_Y ≤ V_Y := Y.basicOpen_le r
  let U : P.Opens := p₁ ⁻¹ᵁ W_X ⊓ p₂ ⁻¹ᵁ W_Y
  have hyU : y ∈ U := ⟨hxX, htr⟩
  let : Algebra Γ(Z, W_Z) Γ(X, W_X) := (g₁.appLE W_Z W_X hXZ).hom.toAlgebra
  let : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := (g₂.appLE W_Z W_Y hYZ).hom.toAlgebra
  let D := CommRingCat.of (Γ(X, W_X) ⊗[Γ(Z, W_Z)] Γ(Y, W_Y))
  let eU : Spec D ≅ U.toScheme := affinePullbackOpenIso hpb hZ hX hXZ hY hYZ
  let ψ : Spec D ⟶ P := eU.hom ≫ U.ι
  have hψ_open : IsOpenImmersion ψ := inferInstance
  have hU_aff : IsAffineOpen U := by
    have hψ_range : Set.range ψ = (U : Set P) := by
      rw [← Scheme.Opens.range_ι U]
      ext p
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨eU.hom q, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨eU.inv u, by
          change U.ι ((eU.inv ≫ eU.hom) u) = U.ι u; rw [eU.inv_hom_id]; rfl⟩
    have h1 : ψ.opensRange = U := by ext p; exact (Set.ext_iff.mp hψ_range p)
    rw [← h1]
    exact isAffineOpen_opensRange ψ
  obtain ⟨s, a, h_eq, hys⟩ := exists_basicOpen_le_affine_inter hWP hU_aff y ⟨hyW, hyU⟩
  refine ⟨s, hys, ?_⟩
  let : Module Γ(Y, V_Y) Γ(F, P.basicOpen s) :=
    Module.compHom Γ(F, P.basicOpen s) (p₂.appLE V_Y (P.basicOpen s) ((P.basicOpen_le s).trans hWV)).hom
  let : Module Γ(Y, V_Y) Γ(F, P.basicOpen a) :=
    Module.compHom Γ(F, P.basicOpen a)
      (p₂.appLE V_Y (P.basicOpen a) ((P.basicOpen_le a).trans (fun p hp => hWY_le hp.2))).hom
  let e_sa : Γ(F, P.basicOpen s) ≃ₗ[Γ(Y, V_Y)] Γ(F, P.basicOpen a) :=
    { toFun := fun x => F.presheaf.map (eqToHom h_eq.symm).op x
      invFun := fun x => F.presheaf.map (eqToHom h_eq).op x
      left_inv := fun x => by
        change (F.presheaf.map (eqToHom h_eq.symm).op ≫ F.presheaf.map (eqToHom h_eq).op) x = x
        rw [← Functor.map_comp]; simp
      right_inv := fun x => by
        change (F.presheaf.map (eqToHom h_eq).op ≫ F.presheaf.map (eqToHom h_eq.symm).op) x = x
        rw [← Functor.map_comp]; simp
      map_add' := fun x₁ x₂ => map_add _ x₁ x₂
      map_smul' := fun c x => by
        have hsmul := F.val.map_smul (eqToHom h_eq.symm).op
          (p₂.appLE V_Y (P.basicOpen s) ((P.basicOpen_le s).trans hWV) c) x
        refine hsmul.trans ?_
        congr 1
        change (p₂.appLE V_Y (P.basicOpen s) _ ≫ P.presheaf.map (eqToHom h_eq.symm).op) c = _
        rw [Scheme.Hom.appLE_map]; rfl }
  suffices hFlat_a : Module.Flat Γ(Y, V_Y) Γ(F, P.basicOpen a) from
    Module.Flat.of_linearEquiv e_sa
  let : Algebra Γ(Y, V_Y) Γ(Y, W_Y) := (Y.presheaf.map (homOfLE hWY_le).op).hom.toAlgebra
  have hLoc_r : IsLocalization.Away r Γ(Y, W_Y) := hVY.isLocalization_basicOpen r
  have hFlat_C : Module.Flat Γ(Y, V_Y) Γ(Y, W_Y) := IsLocalization.flat Γ(Y, W_Y) (Submonoid.powers r)
  let : Module Γ(Y, W_Y) Γ(F, P.basicOpen a) :=
    Module.compHom Γ(F, P.basicOpen a)
      (p₂.appLE W_Y (P.basicOpen a) ((P.basicOpen_le a).trans (fun _ hp => hp.2))).hom
  have : IsScalarTower Γ(Y, V_Y) Γ(Y, W_Y) Γ(F, P.basicOpen a) :=
    ⟨fun c₁ c₂ x => by
      change (p₂.appLE W_Y (P.basicOpen a) _ (Y.presheaf.map (homOfLE hWY_le).op c₁ * c₂)) • x =
        (p₂.appLE V_Y (P.basicOpen a) _ c₁) • (p₂.appLE W_Y (P.basicOpen a) _ c₂ • x)
      rw [map_mul, mul_smul]
      congr 1
      change (Y.presheaf.map (homOfLE hWY_le).op ≫ p₂.appLE W_Y (P.basicOpen a) _) c₁ = _
      rw [Scheme.Hom.map_appLE]⟩
  suffices hFlat_Ca : Module.Flat Γ(Y, W_Y) Γ(F, P.basicOpen a) from
    Module.Flat.trans Γ(Y, V_Y) Γ(Y, W_Y) Γ(F, P.basicOpen a)
  let : Algebra Γ(Y, W_Y) Γ(P, U) := (p₂.appLE W_Y U (fun _ hp => hp.2)).hom.toAlgebra
  let : Module Γ(Y, W_Y) Γ(F, U) := Module.compHom Γ(F, U) (p₂.appLE W_Y U (fun _ hp => hp.2)).hom
  have : IsScalarTower Γ(Y, W_Y) Γ(P, U) Γ(F, U) :=
    ⟨fun c b x => by
      change (p₂.appLE W_Y U (fun _ hp => hp.2) c * b) • x =
        p₂.appLE W_Y U (fun _ hp => hp.2) c • (b • x)
      exact mul_smul _ _ _⟩
  let : Module Γ(P, U) Γ(F, P.basicOpen a) :=
    Module.compHom Γ(F, P.basicOpen a) (P.presheaf.map (homOfLE (P.basicOpen_le a)).op).hom
  have : IsScalarTower Γ(Y, W_Y) Γ(P, U) Γ(F, P.basicOpen a) :=
    ⟨fun c b x => by
      change (P.presheaf.map (homOfLE (P.basicOpen_le a)).op (p₂.appLE W_Y U _ c * b)) • x =
        p₂.appLE W_Y (P.basicOpen a) _ c • (P.presheaf.map (homOfLE (P.basicOpen_le a)).op b • x)
      rw [map_mul, mul_smul]
      congr 1
      change (p₂.appLE W_Y U _ ≫ P.presheaf.map (homOfLE (P.basicOpen_le a)).op) c = _
      rw [Scheme.Hom.appLE_map]⟩
  let res_a : Γ(F, U) →ₗ[Γ(P, U)] Γ(F, P.basicOpen a) :=
    { toFun := fun x => F.presheaf.map (homOfLE (P.basicOpen_le a)).op x
      map_add' := fun x₁ x₂ => map_add _ x₁ x₂
      map_smul' := fun b x =>
        F.val.map_smul (homOfLE (P.basicOpen_le a)).op b x }
  have hLoc_a : IsLocalizedModule (Submonoid.powers a) res_a :=
    isLocalizedModule_away_of_isQuasicoherent F U hU_aff a Γ(F, P.basicOpen a) (AddEquiv.refl _)
      (fun _ _ => rfl) res_a (fun _ => rfl)
  have hFlat_CU : Module.Flat Γ(Y, W_Y) Γ(F, U) :=
    flat_pullback_affineOpen hpb G hZ hX hXZ hY hYZ (hflat W_Z W_X hZ hX hXZ)
  exact flat_of_isLocalizedModule_base (Submonoid.powers a) res_a

/-! ### Section 5: Pushforward along `ι_{S'}`, construction of `φ`, injectivity, left inverse, and naturality -/

private lemma range_comp_scheme {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) :
    Set.range (g ≫ h) = h '' Set.range g := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨g a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

private lemma isPullback_openBaseChange {U X S : Scheme.{u}} (ι : U ⟶ X) (f : X ⟶ S) (S' : Over S) :
    IsPullback (pullback.fst (ι ≫ f) S'.hom) (openBaseChange ι f S') ι (pullback.fst f S'.hom) := by
  have houter : IsPullback (pullback.fst (ι ≫ f) S'.hom) (pullback.snd (ι ≫ f) S'.hom) (ι ≫ f) S'.hom :=
    IsPullback.of_hasPullback (ι ≫ f) S'.hom
  have hbot : IsPullback (pullback.fst f S'.hom) (pullback.snd f S'.hom) f S'.hom :=
    IsPullback.of_hasPullback f S'.hom
  have h1 : openBaseChange ι f S' ≫ pullback.fst f S'.hom = pullback.fst (ι ≫ f) S'.hom ≫ ι :=
    pullback.lift_fst _ _ _
  have h2 : openBaseChange ι f S' ≫ pullback.snd f S'.hom = pullback.snd (ι ≫ f) S'.hom :=
    pullback.lift_snd _ _ _
  have houter' : IsPullback (pullback.fst (ι ≫ f) S'.hom)
      (openBaseChange ι f S' ≫ pullback.snd f S'.hom) (ι ≫ f) S'.hom := by
    rw [h2]; exact houter
  exact IsPullback.of_bot houter' h1.symm hbot

private lemma isOpenImmersion_openBaseChange {U X S : Scheme.{u}} (ι : U ⟶ X) [IsOpenImmersion ι]
    (f : X ⟶ S) (S' : Over S) :
    IsOpenImmersion (openBaseChange ι f S') :=
  MorphismProperty.of_isPullback (isPullback_openBaseChange ι f S') inferInstance

private lemma isIso_pullbackPushforward_counit {W Y : Scheme.{u}} (g : W ⟶ Y) [IsOpenImmersion g]
    (F : W.Modules) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F) := by
  have h : ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app ((Scheme.Modules.pushforward g).obj F)) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F =
      (Scheme.Modules.restrictAdjunction g).counit.app F :=
    Adjunction.leftAdjointUniq_hom_app_counit _ _ _
  have : IsIso ((Scheme.Modules.restrictAdjunction g).counit.app F) := inferInstance
  have : IsIso (((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
      ((Scheme.Modules.pushforward g).obj F)) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app ((Scheme.Modules.pushforward g).obj F)) _


private lemma adj_map_homEquiv_counit {W Y : Scheme.{u}} (g : W ⟶ Y) {A : Y.Modules} {B : W.Modules}
    (f : (Scheme.Modules.pullback g).obj A ⟶ B) :
    (Scheme.Modules.pullback g).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A B f) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app B = f := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_counit
    (g := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A B) f)
  exact h.symm.trans (Equiv.symm_apply_apply _ _)

private lemma moduleSupport_pushforward_of_closed {W Y : Scheme.{u}} (g : W ⟶ Y) [IsOpenImmersion g]
    (F : W.Modules) (hclosed : IsClosed (g '' moduleSupport F)) :
    moduleSupport ((Scheme.Modules.pushforward g).obj F) = g '' moduleSupport F := by
  let F' : Y.Modules := (Scheme.Modules.pushforward g).obj F
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F) :=
    isIso_pullbackPushforward_counit g F
  let ec : (Scheme.Modules.pullback g).obj F' ≅ F :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app F)
  ext y
  constructor
  · intro hy
    by_contra hny
    apply hy
    let V : Y.Opens := ⟨(g '' moduleSupport F)ᶜ, hclosed.isOpen_compl⟩
    have hyV : y ∈ V := hny
    refine ⟨fun s₁ s₂ => ?_⟩
    obtain ⟨U₁, hyU₁, x₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq F'.presheaf s₁
    obtain ⟨U₂, hyU₂, x₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq F'.presheaf s₂
    let U₀ : Y.Opens := U₁ ⊓ U₂ ⊓ V
    have hyU₀ : y ∈ U₀ := ⟨⟨hyU₁, hyU₂⟩, hyV⟩
    have hsub : Subsingleton Γ(F', U₀) := by
      refine ⟨fun a b => ?_⟩
      apply TopCat.Presheaf.IsSheaf.section_ext (F := F.presheaf) F.isSheaf
      intro w hw
      have hgw : g w ∈ V := hw.2
      have hw_nsupp : w ∉ moduleSupport F := fun hw_s => hgw ⟨w, hw_s, rfl⟩
      have hstalk_sub : Subsingleton (F.presheaf.stalk w) := Classical.not_not.mp hw_nsupp
      have hgerm : F.presheaf.germ (g ⁻¹ᵁ U₀) w hw a = F.presheaf.germ (g ⁻¹ᵁ U₀) w hw b :=
        Subsingleton.elim _ _
      obtain ⟨U', hwU', hU'le, _, hEq⟩ := TopCat.Presheaf.germ_eq F.presheaf w hw hw a b hgerm
      exact ⟨U', hU'le.le, hwU', hEq⟩
    have hle1 : U₀ ≤ U₁ := le_trans inf_le_left inf_le_left
    have hle2 : U₀ ≤ U₂ := le_trans inf_le_left inf_le_right
    have heq0 : F'.presheaf.map (homOfLE hle1).op x₁ = F'.presheaf.map (homOfLE hle2).op x₂ :=
      Subsingleton.elim _ _
    rw [← TopCat.Presheaf.germ_res_apply F'.presheaf (homOfLE hle1) y hyU₀ x₁,
      ← TopCat.Presheaf.germ_res_apply F'.presheaf (homOfLE hle2) y hyU₀ x₂, heq0]
  · rintro ⟨w, hw, rfl⟩
    intro hsub
    apply hw
    have h1 : Subsingleton (((Scheme.Modules.pullback g).obj F').presheaf.stalk w) :=
      (subsingleton_stalk_pullback_openImmersion g F' w).mpr hsub
    exact (subsingleton_stalk_of_iso ec w).mp h1

private lemma isFlatOver_pullback_openImmersion {W Y S' : Scheme.{u}}
    (g : W ⟶ Y) [IsOpenImmersion g] (p : Y ⟶ S') (G : Y.Modules)
    (hflat : IsFlatOver p G) :
    IsFlatOver (g ≫ p) ((Scheme.Modules.pullback g).obj G) := by
  intro V U hV hU hUV
  have hImg_aff : IsAffineOpen (g ''ᵁ U) := hU.image_of_isOpenImmersion g
  have hImg_le : g ''ᵁ U ≤ p ⁻¹ᵁ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hUV hw
  have hflat_img : @Module.Flat Γ(S', V) Γ(G, g ''ᵁ U) _ _
      (Module.compHom Γ(G, g ''ᵁ U) (p.appLE V (g ''ᵁ U) hImg_le).hom) :=
    hflat V (g ''ᵁ U) hV hImg_aff hImg_le
  let e_iso : (Scheme.Modules.restrictFunctor g).obj G ≅ (Scheme.Modules.pullback g).obj G :=
    (Scheme.Modules.restrictFunctorIsoPullback g).app G
  let : Module Γ(S', V) Γ(G, g ''ᵁ U) :=
    Module.compHom Γ(G, g ''ᵁ U) (p.appLE V (g ''ᵁ U) hImg_le).hom
  let : Module Γ(S', V) Γ((Scheme.Modules.pullback g).obj G, U) :=
    Module.compHom _ ((g ≫ p).appLE V U hUV).hom
  let e_lin : Γ((Scheme.Modules.pullback g).obj G, U) ≃ₗ[Γ(S', V)] Γ(G, g ''ᵁ U) :=
    { toFun := fun x => (e_iso.inv.val.app (Opposite.op U)).hom x
      invFun := fun x => (e_iso.hom.val.app (Opposite.op U)).hom x
      left_inv := fun x => by
        change ((e_iso.inv ≫ e_iso.hom).val.app (Opposite.op U)).hom x = x
        rw [e_iso.inv_hom_id]; rfl
      right_inv := fun x => by
        change ((e_iso.hom ≫ e_iso.inv).val.app (Opposite.op U)).hom x = x
        rw [e_iso.hom_inv_id]; rfl
      map_add' := fun x₁ x₂ => map_add _ x₁ x₂
      map_smul' := fun c x => by
        let y' : Γ(G, g ''ᵁ U) := (e_iso.inv.val.app (Opposite.op U)).hom x
        have hsmul := (e_iso.inv.val.app (Opposite.op U)).hom.map_smul ((g ≫ p).appLE V U hUV c) x
        refine hsmul.trans ?_
        change (g.appIso U).inv ((g ≫ p).appLE V U hUV c) • y' = (p.appLE V (g ''ᵁ U) hImg_le c) • y'
        congr 1
        apply (ConcreteCategory.bijective_of_isIso (g.appIso U).hom).1
        change ((g.appIso U).inv ≫ (g.appIso U).hom) ((g ≫ p).appLE V U hUV c) =
          (p.appLE V (g ''ᵁ U) hImg_le ≫ (g.appIso U).hom) c
        rw [Iso.inv_hom_id, Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
        rfl }
  exact Module.Flat.of_linearEquiv e_lin

private lemma epi_to_isZero {Y : Scheme.{u}} {A B : Y.Modules} (f : A ⟶ B) (hB : IsZero B) :
    Epi f := by
  constructor
  intro Z g₁ g₂ _
  exact hB.eq_of_src g₁ g₂

private lemma isIso_between_isZero {Y : Scheme.{u}} {A B : Y.Modules} (f : A ⟶ B)
    (hA : IsZero A) (hB : IsZero B) : IsIso f :=
  ⟨⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

private lemma isClosed_pushforward_support {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) (b : QuotRep (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S') :
    IsClosed (openBaseChange ι f S' '' moduleSupport b.module) := by
  let ιS' := openBaseChange ι f S'
  have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
  have hιS'_snd : ιS' ≫ pullback.snd f S'.hom = pullback.snd (ι ≫ f) S'.hom :=
    pullback.lift_snd _ _ _
  obtain ⟨Z, j, hj_cl, hj_rng, hj_prop⟩ := b.properSupport
  have : IsClosedImmersion j := hj_cl
  have : IsProper (j ≫ pullback.snd (ι ≫ f) S'.hom) := hj_prop
  have : IsProper (pullback.snd f S'.hom) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f S'.hom) inferInstance
  have : IsProper ((j ≫ ιS') ≫ pullback.snd f S'.hom) := by
    rw [Category.assoc, hιS'_snd]; exact hj_prop
  have : IsProper (j ≫ ιS') := IsProper.of_comp (j ≫ ιS') (pullback.snd f S'.hom)
  have hrange_jι : Set.range (j ≫ ιS') = ιS' '' moduleSupport b.module := by
    rw [range_comp_scheme, hj_rng]
  exact hrange_jι ▸ (j ≫ ιS').isClosedMap.isClosed_range


private lemma isQuasicoherent_of_isFinitePresentation {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsFinitePresentation] : M.IsQuasicoherent where
  nonempty_quasicoherentData :=
    ⟨(SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose⟩

private lemma isFinitePresentation_pushforward_of_closed {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) (b : QuotRep (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S') :
    ((Scheme.Modules.pushforward (openBaseChange ι f S')).obj b.module).IsFinitePresentation := by
  let ιS' := openBaseChange ι f S'
  have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
  let F' := (Scheme.Modules.pushforward ιS').obj b.module
  have hclosed_img : IsClosed (ιS' '' moduleSupport b.module) :=
    isClosed_pushforward_support f ι E S' b
  have hsupp_F' : moduleSupport F' = ιS' '' moduleSupport b.module :=
    moduleSupport_pushforward_of_closed ιS' b.module hclosed_img
  let W₁ : (pullback f S'.hom).Opens := ιS'.opensRange
  let W₂ : (pullback f S'.hom).Opens := ⟨(moduleSupport F')ᶜ, (hsupp_F'.symm ▸ hclosed_img).isOpen_compl⟩
  have hcov : W₁ ⊔ W₂ = ⊤ := by
    ext x
    change x ∈ (W₁ : Set _) ∨ x ∈ (W₂ : Set _) ↔ True; simp only [iff_true]
    by_cases hx : x ∈ moduleSupport F'
    · left
      rw [hsupp_F'] at hx
      obtain ⟨u, _, rfl⟩ := hx
      exact ⟨u, rfl⟩
    · right; exact hx
  refine @isFinitePresentation_of_openCover _ F' W₁ W₂ hcov ?_ ?_
  · let eW₁ : pullback (ι ≫ f) S'.hom ≅ W₁.toScheme :=
      IsOpenImmersion.isoOfRangeEq ιS' W₁.ι (by rw [Scheme.Opens.range_ι]; rfl)
    have heW₁_comp : eW₁.hom ≫ W₁.ι = ιS' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let ec : (Scheme.Modules.pullback ιS').obj F' ≅ b.module :=
      @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b.module)
        (isIso_pullbackPushforward_counit ιS' b.module)
    have : b.module.IsFinitePresentation := b.finitePresentation
    have : ((Scheme.Modules.pullback eW₁.inv).obj b.module).IsFinitePresentation :=
      isFinitePresentation_pullback eW₁.inv b.module
    have hW₁_eq : eW₁.inv ≫ ιS' = W₁.ι := by
      rw [← heW₁_comp, ← Category.assoc, eW₁.inv_hom_id, Category.id_comp]
    let eW₁_mod : (Scheme.Modules.restrictFunctor W₁.ι).obj F' ≅
        (Scheme.Modules.pullback eW₁.inv).obj b.module :=
      (Scheme.Modules.restrictFunctorIsoPullback W₁.ι).app F' ≪≫
        (Scheme.Modules.pullbackCongr hW₁_eq.symm).app F' ≪≫
        ((Scheme.Modules.pullbackComp eW₁.inv ιS').app F').symm ≪≫
        (Scheme.Modules.pullback eW₁.inv).mapIso ec
    exact (SheafOfModules.isFinitePresentation W₁.toScheme.ringCatSheaf).prop_of_iso
      eW₁_mod.symm inferInstance
  · exact isFinitePresentation_of_isZero _
      (isZero_restrict_of_disjoint_support W₂.ι F' (fun x hxS => x.2 hxS))

private noncomputable def quotPushforwardRep {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) (b : QuotRep (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S') :
    QuotRep f E S' :=
  { module := (Scheme.Modules.pushforward (openBaseChange ι f S')).obj b.module
    quotMap := (Scheme.Modules.pullbackPushforwardAdjunction (openBaseChange ι f S')).homEquiv _ _
      ((openRestrictBaseIso ι f E S').inv ≫ b.quotMap)
    epi := by
      let ιS' := openBaseChange ι f S'
      have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
      let F' := (Scheme.Modules.pushforward ιS').obj b.module
      let q' := (Scheme.Modules.pullbackPushforwardAdjunction ιS').homEquiv _ _
        ((openRestrictBaseIso ι f E S').inv ≫ b.quotMap)
      have hclosed_img : IsClosed (ιS' '' moduleSupport b.module) :=
        isClosed_pushforward_support f ι E S' b
      have hsupp_F' : moduleSupport F' = ιS' '' moduleSupport b.module :=
        moduleSupport_pushforward_of_closed ιS' b.module hclosed_img
      let W₁ : (pullback f S'.hom).Opens := ιS'.opensRange
      let W₂ : (pullback f S'.hom).Opens := ⟨(moduleSupport F')ᶜ, (hsupp_F'.symm ▸ hclosed_img).isOpen_compl⟩
      have hcov : W₁ ⊔ W₂ = ⊤ := by
        ext x
        change x ∈ (W₁ : Set _) ∨ x ∈ (W₂ : Set _) ↔ True; simp only [iff_true]
        by_cases hx : x ∈ moduleSupport F'
        · left
          rw [hsupp_F'] at hx
          obtain ⟨u, _, rfl⟩ := hx
          exact ⟨u, rfl⟩
        · right; exact hx
      refine @epi_of_openCover _ _ _ q' W₁ W₂ hcov ?_ ?_
      · let eW₁ : pullback (ι ≫ f) S'.hom ≅ W₁.toScheme :=
          IsOpenImmersion.isoOfRangeEq ιS' W₁.ι (by rw [Scheme.Opens.range_ι]; rfl)
        have heW₁_comp : eW₁.hom ≫ W₁.ι = ιS' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
        have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b.module) :=
          isIso_pullbackPushforward_counit ιS' b.module
        let ec : (Scheme.Modules.pullback ιS').obj F' ≅ b.module :=
          asIso ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b.module)
        have hpb_q' : (Scheme.Modules.pullback ιS').map q' ≫ ec.hom =
            (openRestrictBaseIso ι f E S').inv ≫ b.quotMap :=
          adj_map_homEquiv_counit ιS' _
        have : Epi b.quotMap := b.epi
        have : Epi ((openRestrictBaseIso ι f E S').inv ≫ b.quotMap) := inferInstance
        have : Epi ((Scheme.Modules.pullback ιS').map q') := by
          have hEq : (Scheme.Modules.pullback ιS').map q' =
              ((openRestrictBaseIso ι f E S').inv ≫ b.quotMap) ≫ ec.inv := by
            rw [← hpb_q', Category.assoc, ec.hom_inv_id, Category.comp_id]
          rw [hEq]; infer_instance
        let ePB : Scheme.Modules.pullback W₁.ι ⋙ Scheme.Modules.pullback eW₁.hom ≅
            Scheme.Modules.pullback ιS' :=
          Scheme.Modules.pullbackComp eW₁.hom W₁.ι ≪≫ Scheme.Modules.pullbackCongr heW₁_comp
        have : Epi ((Scheme.Modules.pullback eW₁.hom).map ((Scheme.Modules.pullback W₁.ι).map q')) := by
          have hnat := ePB.hom.naturality q'
          dsimp only [Functor.comp_map] at hnat
          have hEq : (Scheme.Modules.pullback eW₁.hom).map ((Scheme.Modules.pullback W₁.ι).map q') =
              (ePB.hom.app _) ≫ (Scheme.Modules.pullback ιS').map q' ≫ (ePB.inv.app _) := by
            rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
          rw [hEq]; infer_instance
        have hpb_W₁_epi : Epi ((Scheme.Modules.pullback W₁.ι).map q') := by
          constructor
          intro Z' g₁ g₂ hg
          have hmap : (Scheme.Modules.pullback eW₁.hom).map ((Scheme.Modules.pullback W₁.ι).map q') ≫
              (Scheme.Modules.pullback eW₁.hom).map g₁ =
              (Scheme.Modules.pullback eW₁.hom).map ((Scheme.Modules.pullback W₁.ι).map q') ≫
              (Scheme.Modules.pullback eW₁.hom).map g₂ := by
            rw [← Functor.map_comp, hg, Functor.map_comp]
          have hcancel := (cancel_epi
            ((Scheme.Modules.pullback eW₁.hom).map ((Scheme.Modules.pullback W₁.ι).map q'))).mp hmap
          have h_inv_id : Scheme.Modules.pullback eW₁.hom ⋙ Scheme.Modules.pullback eW₁.inv ≅ 𝟭 _ :=
            Scheme.Modules.pullbackComp eW₁.inv eW₁.hom ≪≫
              Scheme.Modules.pullbackCongr eW₁.inv_hom_id ≪≫ Scheme.Modules.pullbackId _
          have h1 := congr_arg ((Scheme.Modules.pullback eW₁.inv).map) hcancel
          have hn1 := h_inv_id.hom.naturality g₁
          have hn2 := h_inv_id.hom.naturality g₂
          dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2
          calc g₁ = (h_inv_id.inv.app _) ≫ (h_inv_id.hom.app _) ≫ g₁ := by
                rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
            _ = (h_inv_id.inv.app _) ≫ ((Scheme.Modules.pullback eW₁.inv).map
                  ((Scheme.Modules.pullback eW₁.hom).map g₁)) ≫ (h_inv_id.hom.app _) := by
                rw [← hn1]
            _ = (h_inv_id.inv.app _) ≫ ((Scheme.Modules.pullback eW₁.inv).map
                  ((Scheme.Modules.pullback eW₁.hom).map g₂)) ≫ (h_inv_id.hom.app _) := by
                rw [h1]
            _ = (h_inv_id.inv.app _) ≫ (h_inv_id.hom.app _) ≫ g₂ := by
                rw [hn2]
            _ = g₂ := by rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
        have hnat := (Scheme.Modules.restrictFunctorIsoPullback W₁.ι).hom.naturality q'
        have hEq : (Scheme.Modules.restrictFunctor W₁.ι).map q' =
            ((Scheme.Modules.restrictFunctorIsoPullback W₁.ι).hom.app _) ≫
              (Scheme.Modules.pullback W₁.ι).map q' ≫
              ((Scheme.Modules.restrictFunctorIsoPullback W₁.ι).inv.app _) := by
          rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
        rw [hEq]; infer_instance
      · exact epi_to_isZero _ (isZero_restrict_of_disjoint_support W₂.ι F' (fun x hxS => x.2 hxS))
    finitePresentation := isFinitePresentation_pushforward_of_closed f ι E S' b
    flat := by
      let ιS' := openBaseChange ι f S'
      have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
      have : ((Scheme.Modules.pushforward ιS').obj b.module).IsFinitePresentation :=
        isFinitePresentation_pushforward_of_closed f ι E S' b
      have : ((Scheme.Modules.pushforward ιS').obj b.module).IsQuasicoherent :=
        isQuasicoherent_of_isFinitePresentation _
      exact isFlatOver_pushforward_of_closed_support ιS' (pullback.snd f S'.hom) b.module
        (isClosed_pushforward_support f ι E S' b)
        (by dsimp only [ιS', openBaseChange]; rw [pullback.lift_snd]; exact b.flat)
    properSupport := by
      let ιS' := openBaseChange ι f S'
      have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
      have hιS'_snd : ιS' ≫ pullback.snd f S'.hom = pullback.snd (ι ≫ f) S'.hom :=
        pullback.lift_snd _ _ _
      obtain ⟨Z, j, hj_cl, hj_rng, hj_prop⟩ := b.properSupport
      have : IsClosedImmersion j := hj_cl
      have : IsProper (j ≫ pullback.snd (ι ≫ f) S'.hom) := hj_prop
      have : IsProper (pullback.snd f S'.hom) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback f S'.hom) inferInstance
      have : IsProper ((j ≫ ιS') ≫ pullback.snd f S'.hom) := by
        rw [Category.assoc, hιS'_snd]; exact hj_prop
      have : IsProper (j ≫ ιS') := IsProper.of_comp (j ≫ ιS') (pullback.snd f S'.hom)
      have hclosed_jι : IsClosed (Set.range (j ≫ ιS')) := (j ≫ ιS').isClosedMap.isClosed_range
      have hrange_jι : Set.range (j ≫ ιS') = ιS' '' moduleSupport b.module := by
        rw [range_comp_scheme, hj_rng]
      have : IsClosedImmersion (j ≫ ιS') := IsClosedImmersion.of_isPreimmersion (j ≫ ιS') hclosed_jι
      have hsupp_F' : moduleSupport ((Scheme.Modules.pushforward ιS').obj b.module) =
          ιS' '' moduleSupport b.module :=
        moduleSupport_pushforward_of_closed ιS' b.module (hrange_jι ▸ hclosed_jι)
      exact ⟨Z, j ≫ ιS', inferInstance, hrange_jι.trans hsupp_F'.symm, inferInstance⟩ }

private noncomputable def quotMapPhi {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) :
    QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S' → QuotSet f E S' :=
  Quotient.lift (fun b => Quotient.mk (quotSetoid f E S') (quotPushforwardRep f ι E S' b))
    (fun b₁ b₂ ⟨e, he⟩ => by
      apply Quotient.sound
      let ιS' := openBaseChange ι f S'
      have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
      refine ⟨(Scheme.Modules.pushforward ιS').mapIso e, ?_⟩
      change (Scheme.Modules.pullbackPushforwardAdjunction ιS').homEquiv _ _
          ((openRestrictBaseIso ι f E S').inv ≫ b₁.quotMap) ≫
          (Scheme.Modules.pushforward ιS').map e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction ιS').homEquiv _ _
          ((openRestrictBaseIso ι f E S').inv ≫ b₂.quotMap)
      rw [← (Scheme.Modules.pullbackPushforwardAdjunction ιS').homEquiv_naturality_right,
        Category.assoc, he])

private lemma quotMapPhi_isQuotRestriction {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) (η : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S') :
    IsQuotRestriction ι f E S' (quotMapPhi f ι E S' η) η := by
  refine Quotient.inductionOn η fun b => ?_
  let ιS' := openBaseChange ι f S'
  have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
  refine ⟨@asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b.module)
      (isIso_pullbackPushforward_counit ιS' b.module), ?_⟩
  change (openRestrictBaseIso ι f E S').hom ≫
    (Scheme.Modules.pullback ιS').map
      ((Scheme.Modules.pullbackPushforwardAdjunction ιS').homEquiv _ _
        ((openRestrictBaseIso ι f E S').inv ≫ b.quotMap)) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b.module = b.quotMap
  rw [← Category.assoc, Category.assoc, adj_map_homEquiv_counit, Iso.hom_inv_id_assoc]

private lemma quotMapPhi_injective {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (S' : Over S) :
    Function.Injective (quotMapPhi f ι E S') := by
  intro η₁ η₂ h
  refine Quotient.inductionOn₂ η₁ η₂ (fun b₁ b₂ h => ?_) h
  have hEq : QuotEquiv (quotPushforwardRep f ι E S' b₁) (quotPushforwardRep f ι E S' b₂) :=
    Quotient.exact h
  obtain ⟨e, he⟩ := hEq
  apply Quotient.sound
  let ιS' := openBaseChange ι f S'
  have : IsOpenImmersion ιS' := isOpenImmersion_openBaseChange ι f S'
  let ec₁ : (Scheme.Modules.pullback ιS').obj (quotPushforwardRep f ι E S' b₁).module ≅ b₁.module :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b₁.module)
      (isIso_pullbackPushforward_counit ιS' b₁.module)
  let ec₂ : (Scheme.Modules.pullback ιS').obj (quotPushforwardRep f ι E S' b₂).module ≅ b₂.module :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιS').counit.app b₂.module)
      (isIso_pullbackPushforward_counit ιS' b₂.module)
  refine ⟨ec₁.symm ≪≫ (Scheme.Modules.pullback ιS').mapIso e ≪≫ ec₂, ?_⟩
  have h1 : (Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₁).quotMap ≫ ec₁.hom =
      (openRestrictBaseIso ι f E S').inv ≫ b₁.quotMap := by
    dsimp only [ec₁, asIso_hom, quotPushforwardRep]
    exact adj_map_homEquiv_counit ιS' _
  have h2 : (Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₂).quotMap ≫ ec₂.hom =
      (openRestrictBaseIso ι f E S').inv ≫ b₂.quotMap := by
    dsimp only [ec₂, asIso_hom, quotPushforwardRep]
    exact adj_map_homEquiv_counit ιS' _
  have hpb_e : (Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₁).quotMap ≫
      (Scheme.Modules.pullback ιS').map e.hom =
      (Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₂).quotMap := by
    rw [← Functor.map_comp, he]
  have h3 : (openRestrictBaseIso ι f E S').inv ≫ b₁.quotMap ≫
      (ec₁.symm ≪≫ (Scheme.Modules.pullback ιS').mapIso e ≪≫ ec₂).hom =
      (openRestrictBaseIso ι f E S').inv ≫ b₂.quotMap := by
    calc (openRestrictBaseIso ι f E S').inv ≫ b₁.quotMap ≫
          (ec₁.symm ≪≫ (Scheme.Modules.pullback ιS').mapIso e ≪≫ ec₂).hom
        = ((openRestrictBaseIso ι f E S').inv ≫ b₁.quotMap) ≫
          ec₁.inv ≫ (Scheme.Modules.pullback ιS').map e.hom ≫ ec₂.hom := by
            simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      _ = ((Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₁).quotMap ≫ ec₁.hom) ≫
          ec₁.inv ≫ (Scheme.Modules.pullback ιS').map e.hom ≫ ec₂.hom := by rw [h1]
      _ = ((Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₁).quotMap ≫
          (Scheme.Modules.pullback ιS').map e.hom) ≫ ec₂.hom := by
            simp only [Category.assoc, ec₁.hom_inv_id_assoc]
      _ = (Scheme.Modules.pullback ιS').map (quotPushforwardRep f ι E S' b₂).quotMap ≫ ec₂.hom := by
            rw [hpb_e]
      _ = (openRestrictBaseIso ι f E S').inv ≫ b₂.quotMap := h2
  exact (cancel_epi (openRestrictBaseIso ι f E S').inv).mp h3

private lemma pullback_assoc_app {A B C D : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D) (M : D.Modules) :
    (Scheme.Modules.pullbackComp f (g ≫ k)).inv.app M ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g k).inv.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullbackComp (f ≫ g) k).hom.app M =
    (Scheme.Modules.pullbackCongr (Category.assoc f g k).symm).hom.app M := by
  have ha := congr_arg (fun α => α.app M) (Scheme.Modules.pseudofunctor_associativity f g k)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, eqToHom_app] at ha
  exact ha

private lemma pullbackComp_congr_left {A D E : Scheme.{u}} {u₁ u₂ : A ⟶ D} (hu : u₁ = u₂)
    (k : D ⟶ E) (M : E.Modules) :
    (Scheme.Modules.pullbackComp u₁ k).inv.app M ≫
      (Scheme.Modules.pullbackCongr hu).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullbackComp u₂ k).hom.app M =
    (Scheme.Modules.pullbackCongr (by rw [hu] : u₁ ≫ k = u₂ ≫ k)).hom.app M := by
  subst hu
  simp [Scheme.Modules.pullbackCongr]

private lemma pullbackCongr_comp_pullbackComp {A D E : Scheme.{u}} {u₁ u₂ : A ⟶ D} (hu : u₁ = u₂)
    (k : D ⟶ E) (M : E.Modules) :
    (Scheme.Modules.pullbackCongr hu).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullbackComp u₂ k).hom.app M =
    (Scheme.Modules.pullbackComp u₁ k).hom.app M ≫
      (Scheme.Modules.pullbackCongr (by rw [hu] : u₁ ≫ k = u₂ ≫ k)).hom.app M := by
  subst hu
  simp [Scheme.Modules.pullbackCongr]

private lemma pullback_assoc_app_inv {A B C D : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D) (M : D.Modules) :
    (Scheme.Modules.pullbackComp f g).inv.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g k).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ k)).hom.app M =
    (Scheme.Modules.pullbackComp (f ≫ g) k).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Category.assoc f g k)).hom.app M := by
  have ha := pullback_assoc_app f g k M
  have h1 : (Scheme.Modules.pullbackComp f (g ≫ k)).inv.app M ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g k).inv.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback k).obj M) =
      (Scheme.Modules.pullbackCongr (Category.assoc f g k).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp (f ≫ g) k).inv.app M := by
    have h0 := congr_arg (· ≫ (Scheme.Modules.pullbackComp (f ≫ g) k).inv.app M) ha
    simp only [Category.assoc, Iso.hom_inv_id_app] at h0
    dsimp only [Functor.comp_obj] at h0
    simpa only [Category.comp_id] using h0
  have hprod : ((Scheme.Modules.pullbackComp f (g ≫ k)).inv.app M ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g k).inv.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback k).obj M)) ≫
      ((Scheme.Modules.pullbackComp f g).inv.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g k).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ k)).hom.app M) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      Iso.inv_hom_id_app]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  rw [h1, Category.assoc] at hprod
  have h2 := congr_arg
    ((Scheme.Modules.pullbackComp (f ≫ g) k).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Category.assoc f g k)).hom.app M ≫ ·) hprod
  have hcongr_inv : (Scheme.Modules.pullbackCongr (Category.assoc f g k)).hom.app M ≫
      (Scheme.Modules.pullbackCongr (Category.assoc f g k).symm).hom.app M = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  simp only [Category.comp_id] at h2
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr (Category.assoc f g k)).hom.app M),
    hcongr_inv, Category.id_comp, ← Category.assoc ((Scheme.Modules.pullbackComp (f ≫ g) k).hom.app M),
    Iso.hom_inv_id_app, Category.id_comp] at h2
  exact h2

private lemma pullback_square_coherence {A B C D E : Scheme.{u}}
    (f₁ : A ⟶ B) (f₂ : B ⟶ D) (g₁ : A ⟶ C) (g₂ : C ⟶ D) (k : D ⟶ E)
    (hsq : f₁ ≫ f₂ = g₁ ≫ g₂) (M : E.Modules) :
    (Scheme.Modules.pullbackComp f₁ (f₂ ≫ k)).inv.app M ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp f₂ k).inv.app M) ≫
      (Scheme.Modules.pullbackComp f₁ f₂).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback k).obj M) ≫
      (Scheme.Modules.pullback g₁).map ((Scheme.Modules.pullbackComp g₂ k).hom.app M) ≫
      (Scheme.Modules.pullbackComp g₁ (g₂ ≫ k)).hom.app M =
    (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsq, Category.assoc] :
      f₁ ≫ f₂ ≫ k = g₁ ≫ g₂ ≫ k)).hom.app M := by
  have h1 : (Scheme.Modules.pullbackComp f₁ (f₂ ≫ k)).inv.app M ≫
      (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp f₂ k).inv.app M) ≫
      (Scheme.Modules.pullbackComp f₁ f₂).hom.app ((Scheme.Modules.pullback k).obj M) =
      (Scheme.Modules.pullbackCongr (Category.assoc f₁ f₂ k).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp (f₁ ≫ f₂) k).inv.app M := by
    have h0 := congr_arg (· ≫ (Scheme.Modules.pullbackComp (f₁ ≫ f₂) k).inv.app M)
      (pullback_assoc_app f₁ f₂ k M)
    simp only [Category.assoc, Iso.hom_inv_id_app] at h0
    dsimp only [Functor.comp_obj] at h0
    simpa only [Category.comp_id] using h0
  have h2 := pullback_assoc_app_inv g₁ g₂ k M
  have hcongr := pullbackComp_congr_left hsq k M
  calc (Scheme.Modules.pullbackComp f₁ (f₂ ≫ k)).inv.app M ≫
        (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp f₂ k).inv.app M) ≫
        (Scheme.Modules.pullbackComp f₁ f₂).hom.app ((Scheme.Modules.pullback k).obj M) ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback k).obj M) ≫
        (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback k).obj M) ≫
        (Scheme.Modules.pullback g₁).map ((Scheme.Modules.pullbackComp g₂ k).hom.app M) ≫
        (Scheme.Modules.pullbackComp g₁ (g₂ ≫ k)).hom.app M
      = ((Scheme.Modules.pullbackComp f₁ (f₂ ≫ k)).inv.app M ≫
          (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullbackComp f₂ k).inv.app M) ≫
          (Scheme.Modules.pullbackComp f₁ f₂).hom.app ((Scheme.Modules.pullback k).obj M)) ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback k).obj M) ≫
        ((Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback k).obj M) ≫
          (Scheme.Modules.pullback g₁).map ((Scheme.Modules.pullbackComp g₂ k).hom.app M) ≫
          (Scheme.Modules.pullbackComp g₁ (g₂ ≫ k)).hom.app M) := by simp only [Category.assoc]
    _ = (Scheme.Modules.pullbackCongr (Category.assoc f₁ f₂ k).symm).hom.app M ≫
        ((Scheme.Modules.pullbackComp (f₁ ≫ f₂) k).inv.app M ≫
          (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback k).obj M) ≫
          (Scheme.Modules.pullbackComp (g₁ ≫ g₂) k).hom.app M) ≫
        (Scheme.Modules.pullbackCongr (Category.assoc g₁ g₂ k)).hom.app M := by
          rw [h1, h2]; simp only [Category.assoc]
    _ = (Scheme.Modules.pullbackCongr (Category.assoc f₁ f₂ k).symm).hom.app M ≫
        (Scheme.Modules.pullbackCongr (by rw [hsq] : (f₁ ≫ f₂) ≫ k = (g₁ ≫ g₂) ≫ k)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc g₁ g₂ k)).hom.app M := by rw [hcongr]
    _ = (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsq, Category.assoc] :
          f₁ ≫ f₂ ≫ k = g₁ ≫ g₂ ≫ k)).hom.app M := by simp [Scheme.Modules.pullbackCongr]

private lemma openBaseChange_baseChangeMap_comm {U X S : Scheme.{u}}
    (ι : U ⟶ X) (f : X ⟶ S) {T S' : Over S} (h : T ⟶ S') :
    openBaseChange ι f T ≫ baseChangeMap f h = baseChangeMap (ι ≫ f) h ≫ openBaseChange ι f S' := by
  apply pullback.hom_ext
  · dsimp only [openBaseChange, baseChangeMap]
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
      Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  · dsimp only [openBaseChange, baseChangeMap]
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
      Category.assoc, pullback.lift_snd, pullback.lift_snd]

set_option maxHeartbeats 800000 in
private lemma openRestrict_pullbackBase_coherence {U X S : Scheme.{u}}
    (ι : U ⟶ X) [IsOpenImmersion ι] (f : X ⟶ S) (E : X.Modules)
    {T S' : Over S} (h : T ⟶ S') :
    let ιT := openBaseChange ι f T
    let ιS := openBaseChange ι f S'
    let hX := baseChangeMap f h
    let hU := baseChangeMap (ι ≫ f) h
    have hsq : ιT ≫ hX = hU ≫ ιS := openBaseChange_baseChangeMap_comm ι f h
    (openRestrictBaseIso ι f E T).hom ≫
      (Scheme.Modules.pullback ιT).map (pullbackBaseIso f E h).hom ≫
      (Scheme.Modules.pullbackComp ιT hX).hom.app ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E) ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E) ≫
      (Scheme.Modules.pullbackComp hU ιS).inv.app ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj E) =
    (pullbackBaseIso (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) h).hom ≫
      (Scheme.Modules.pullback hU).map (openRestrictBaseIso ι f E S').hom := by
  intro ιT ιS hX hU hsq
  let pT := pullback.fst f T.hom
  let pS := pullback.fst f S'.hom
  let pUT := pullback.fst (ι ≫ f) T.hom
  let pUS := pullback.fst (ι ≫ f) S'.hom
  have h1 : hX ≫ pS = pT := pullback.lift_fst _ _ _
  have h2 : hU ≫ pUS = pUT := pullback.lift_fst _ _ _
  have h3 : ιT ≫ pT = pUT ≫ ι := pullback.lift_fst _ _ _
  have h4 : ιS ≫ pS = pUS ≫ ι := pullback.lift_fst _ _ _
  let eE := (Scheme.Modules.restrictFunctorIsoPullback ι).app E
  have hrhs_nat :
      (pullbackBaseIso (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) h).hom ≫
        (Scheme.Modules.pullback hU).map ((Scheme.Modules.pullback pUS).map eE.hom) =
      (Scheme.Modules.pullback pUT).map eE.hom ≫
        (pullbackBaseIso (ι ≫ f) ((Scheme.Modules.pullback ι).obj E) h).hom := by
    change (Scheme.Modules.pullbackCongr h2.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp hU pUS).inv.app _ ≫
        (Scheme.Modules.pullback hU).map ((Scheme.Modules.pullback pUS).map eE.hom) =
      (Scheme.Modules.pullback pUT).map eE.hom ≫
        (Scheme.Modules.pullbackCongr h2.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp hU pUS).inv.app _
    have hn1 := (Scheme.Modules.pullbackCongr h2.symm).hom.naturality eE.hom
    have hn2 := (Scheme.Modules.pullbackComp hU pUS).inv.naturality eE.hom
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn1 hn2
    rw [← hn2, ← Category.assoc, ← hn1, Category.assoc]
  have h_open_T : (openRestrictBaseIso ι f E T).hom =
      (Scheme.Modules.pullback pUT).map eE.hom ≫
      (Scheme.Modules.pullbackComp pUT ι).hom.app E ≫
      (Scheme.Modules.pullbackCongr h3.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp ιT pT).inv.app E := by
    simp only [openRestrictBaseIso, Iso.trans_hom, Functor.mapIso_hom]
    rfl
  have h_open_S : (openRestrictBaseIso ι f E S').hom =
      (Scheme.Modules.pullback pUS).map eE.hom ≫
      (Scheme.Modules.pullbackComp pUS ι).hom.app E ≫
      (Scheme.Modules.pullbackCongr h4.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp ιS pS).inv.app E := by
    simp only [openRestrictBaseIso, Iso.trans_hom, Functor.mapIso_hom]
    rfl
  rw [h_open_T, h_open_S]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ ((Scheme.Modules.pullback hU).map ((Scheme.Modules.pullback pUS).map eE.hom)),
    hrhs_nat, Category.assoc]
  congr 1
  have h_pb_f : (pullbackBaseIso f E h).hom =
      (Scheme.Modules.pullbackCongr h1.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp hX pS).inv.app E := rfl
  have h_pb_u : (pullbackBaseIso (ι ≫ f) ((Scheme.Modules.pullback ι).obj E) h).hom =
      (Scheme.Modules.pullbackCongr h2.symm).hom.app ((Scheme.Modules.pullback ι).obj E) ≫
      (Scheme.Modules.pullbackComp hU pUS).inv.app ((Scheme.Modules.pullback ι).obj E) := rfl
  rw [h_pb_f, h_pb_u]
  simp only [Functor.map_comp, Category.assoc]
  have hcongr_nat : ∀ {A B C : Scheme.{u}} (u : A ⟶ B) {v₁ v₂ : B ⟶ C} (hv : v₁ = v₂)
      (M : C.Modules),
      (Scheme.Modules.pullbackComp u v₁).inv.app M ≫
        (Scheme.Modules.pullback u).map ((Scheme.Modules.pullbackCongr hv).hom.app M) =
      (Scheme.Modules.pullbackCongr (by rw [hv] : u ≫ v₁ = u ≫ v₂)).hom.app M ≫
        (Scheme.Modules.pullbackComp u v₂).inv.app M := by
    rintro A B C u v _ rfl M
    simp [Scheme.Modules.pullbackCongr]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp ιT pT).inv.app E), hcongr_nat ιT h1.symm E,
    Category.assoc]
  have hsq1 := pullback_square_coherence ιT hX hU ιS pS hsq E
  have hsq1' : (Scheme.Modules.pullbackComp ιT (hX ≫ pS)).inv.app E ≫
      (Scheme.Modules.pullback ιT).map ((Scheme.Modules.pullbackComp hX pS).inv.app E) ≫
      (Scheme.Modules.pullbackComp ιT hX).hom.app ((Scheme.Modules.pullback pS).obj E) ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app ((Scheme.Modules.pullback pS).obj E) ≫
      (Scheme.Modules.pullbackComp hU ιS).inv.app ((Scheme.Modules.pullback pS).obj E) =
    (Scheme.Modules.pullbackCongr (by rw [← Category.assoc, hsq, Category.assoc] :
      ιT ≫ hX ≫ pS = hU ≫ ιS ≫ pS)).hom.app E ≫
      (Scheme.Modules.pullbackComp hU (ιS ≫ pS)).inv.app E ≫
      (Scheme.Modules.pullback hU).map ((Scheme.Modules.pullbackComp ιS pS).inv.app E) := by
    have h0 := congr_arg (· ≫ (Scheme.Modules.pullbackComp hU (ιS ≫ pS)).inv.app E ≫
      (Scheme.Modules.pullback hU).map ((Scheme.Modules.pullbackComp ιS pS).inv.app E)) hsq1
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id_app] at h0
    dsimp only [Functor.comp_obj] at h0
    simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using h0
  rw [hsq1']
  have hU_rhs : (Scheme.Modules.pullbackComp hU pUS).inv.app ((Scheme.Modules.pullback ι).obj E) ≫
      (Scheme.Modules.pullback hU).map ((Scheme.Modules.pullbackComp pUS ι).hom.app E) =
      (Scheme.Modules.pullbackComp (hU ≫ pUS) ι).hom.app E ≫
        (Scheme.Modules.pullbackCongr (Category.assoc hU pUS ι)).hom.app E ≫
        (Scheme.Modules.pullbackComp hU (pUS ≫ ι)).inv.app E := by
    have h0 := congr_arg (· ≫ (Scheme.Modules.pullbackComp hU (pUS ≫ ι)).inv.app E)
      (pullback_assoc_app_inv hU pUS ι E)
    simp only [Category.assoc, Iso.hom_inv_id_app] at h0
    dsimp only [Functor.comp_obj] at h0
    simpa only [Category.comp_id] using h0
  rw [← Category.assoc ((Scheme.Modules.pullbackComp hU pUS).inv.app _), hU_rhs]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp hU (pUS ≫ ι)).inv.app E),
    hcongr_nat hU h4.symm E]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr h2.symm).hom.app _),
    pullbackCongr_comp_pullbackComp h2.symm ι E]
  simp only [Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 2
  simp [Scheme.Modules.pullbackCongr]

private lemma quotMapPhi_natural {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (T S' : Over S) (h : T ⟶ S')
    (η : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) S')
    (ζ : QuotSet (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) T)
    (hpb : IsQuotPullback (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) h η ζ) :
    IsQuotPullback f E h (quotMapPhi f ι E S' η) (quotMapPhi f ι E T ζ) := by
  refine Quotient.inductionOn₂ η ζ (fun a b hpb => ?_) hpb
  obtain ⟨e, he⟩ := hpb
  let ιT := openBaseChange ι f T
  let ιS := openBaseChange ι f S'
  let hX := baseChangeMap f h
  let hU := baseChangeMap (ι ≫ f) h
  have : IsOpenImmersion ιT := isOpenImmersion_openBaseChange ι f T
  have : IsOpenImmersion ιS := isOpenImmersion_openBaseChange ι f S'
  have hsq : ιT ≫ hX = hU ≫ ιS := openBaseChange_baseChangeMap_comm ι f h
  let a' := quotPushforwardRep f ι E S' a
  let b' := quotPushforwardRep f ι E T b
  let ecS : (Scheme.Modules.pullback ιS).obj a'.module ≅ a.module :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιS).counit.app a.module)
      (isIso_pullbackPushforward_counit ιS a.module)
  let ecT : (Scheme.Modules.pullback ιT).obj b'.module ≅ b.module :=
    @asIso _ _ _ _ ((Scheme.Modules.pullbackPushforwardAdjunction ιT).counit.app b.module)
      (isIso_pullbackPushforward_counit ιT b.module)
  let e_sq : (Scheme.Modules.pullback ιT).obj ((Scheme.Modules.pullback hX).obj a'.module) ≅ b.module :=
    (Scheme.Modules.pullbackComp ιT hX).app a'.module ≪≫
      (Scheme.Modules.pullbackCongr hsq).app a'.module ≪≫
      ((Scheme.Modules.pullbackComp hU ιS).app a'.module).symm ≪≫
      (Scheme.Modules.pullback hU).mapIso ecS ≪≫ e
  let α : (Scheme.Modules.pullback hX).obj a'.module ⟶ b'.module :=
    (Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv _ _ e_sq.hom
  have hcl_b : IsClosed (ιT '' moduleSupport b.module) :=
    isClosed_pushforward_support f ι E T b
  have hsupp_b' : moduleSupport b'.module = ιT '' moduleSupport b.module :=
    moduleSupport_pushforward_of_closed ιT b.module hcl_b
  let W₁ : (pullback f T.hom).Opens := ιT.opensRange
  let W₂ : (pullback f T.hom).Opens := ⟨(moduleSupport b'.module)ᶜ, (hsupp_b'.symm ▸ hcl_b).isOpen_compl⟩
  have hcov : W₁ ⊔ W₂ = ⊤ := by
    ext x
    change x ∈ (W₁ : Set _) ∨ x ∈ (W₂ : Set _) ↔ True; simp only [iff_true]
    by_cases hx : x ∈ moduleSupport b'.module
    · left
      rw [hsupp_b'] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact ⟨t, rfl⟩
    · right; exact hx
  have hα_iso : IsIso α := by
    refine @isIso_of_openCover _ _ _ α W₁ W₂ hcov ?_ ?_
    · let eW₁ : pullback (ι ≫ f) T.hom ≅ W₁.toScheme :=
        IsOpenImmersion.isoOfRangeEq ιT W₁.ι (by rw [Scheme.Opens.range_ι]; rfl)
      have heW₁_comp : eW₁.hom ≫ W₁.ι = ιT := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hpb_α : (Scheme.Modules.pullback ιT).map α ≫ ecT.hom = e_sq.hom := by
        dsimp only [ecT, asIso_hom, α]
        exact adj_map_homEquiv_counit ιT _
      have : IsIso ((Scheme.Modules.pullback ιT).map α) := by
        have hEq : (Scheme.Modules.pullback ιT).map α = e_sq.hom ≫ ecT.inv := by
          rw [← hpb_α, Category.assoc, ecT.hom_inv_id, Category.comp_id]
        rw [hEq]; infer_instance
      have hW₁_eq : eW₁.inv ≫ ιT = W₁.ι := by
        rw [← heW₁_comp, ← Category.assoc, eW₁.inv_hom_id, Category.id_comp]
      let eW₁_fun : Scheme.Modules.restrictFunctor W₁.ι ≅
          Scheme.Modules.pullback ιT ⋙ Scheme.Modules.pullback eW₁.inv :=
        Scheme.Modules.restrictFunctorIsoPullback W₁.ι ≪≫
          Scheme.Modules.pullbackCongr hW₁_eq.symm ≪≫
          (Scheme.Modules.pullbackComp eW₁.inv ιT).symm
      have hnat := eW₁_fun.hom.naturality α
      dsimp only [Functor.comp_map] at hnat
      have hEq : (Scheme.Modules.restrictFunctor W₁.ι).map α =
          (eW₁_fun.hom.app _) ≫
            (Scheme.Modules.pullback eW₁.inv).map ((Scheme.Modules.pullback ιT).map α) ≫
            (eW₁_fun.inv.app _) := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rw [hEq]; infer_instance
    · have hzero_dst : IsZero ((Scheme.Modules.restrictFunctor W₂.ι).obj b'.module) :=
        isZero_restrict_of_disjoint_support W₂.ι b'.module (fun x hxS => x.2 hxS)
      have hsupp_src_sub : moduleSupport ((Scheme.Modules.pullback hX).obj a'.module) ⊆
          moduleSupport b'.module := by
        have : a'.module.IsFinitePresentation := a'.finitePresentation
        rw [moduleSupport_pullback hX a'.module]
        have hcl_a : IsClosed (ιS '' moduleSupport a.module) :=
          isClosed_pushforward_support f ι E S' a
        have hsupp_a' : moduleSupport a'.module = ιS '' moduleSupport a.module :=
          moduleSupport_pushforward_of_closed ιS a.module hcl_a
        intro x hx
        rw [Set.mem_preimage, hsupp_a'] at hx
        obtain ⟨u, hu_a, hxu⟩ := hx
        have hx_in_ιT : x ∈ Set.range ιT := by
          have hrT : Set.range ιT = (pullback.fst f T.hom) ⁻¹' Set.range ι := by
            have hpbT := isPullback_openBaseChange ι f T
            let ePB := hpbT.isoPullback
            ext y
            constructor
            · rintro ⟨t, rfl⟩
              have hlt : ιT ≫ pullback.fst f T.hom = pullback.fst (ι ≫ f) T.hom ≫ ι :=
                pullback.lift_fst _ _ _
              exact ⟨pullback.fst (ι ≫ f) T.hom t,
                congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hlt.symm) t⟩
            · intro hy
              have hy' : y ∈ Set.range (pullback.snd ι (pullback.fst f T.hom)) := by
                rw [Scheme.Pullback.range_snd]; exact hy
              obtain ⟨z, rfl⟩ := hy'
              exact ⟨ePB.inv z,
                congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hpbT.isoPullback_inv_snd) z⟩
          rw [hrT, Set.mem_preimage]
          have hhX : hX ≫ pullback.fst f S'.hom = pullback.fst f T.hom :=
            pullback.lift_fst _ _ _
          have hfst : pullback.fst f T.hom x = pullback.fst f S'.hom (hX x) :=
            congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hhX.symm) x
          rw [hfst, ← hxu]
          have hlS : ιS ≫ pullback.fst f S'.hom = pullback.fst (ι ≫ f) S'.hom ≫ ι :=
            pullback.lift_fst _ _ _
          exact ⟨pullback.fst (ι ≫ f) S'.hom u,
            congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hlS.symm) u⟩
        obtain ⟨t, rfl⟩ := hx_in_ιT
        have hUt : hU t = u := by
          apply ιS.isOpenEmbedding.injective
          have hsq_t : ιS (hU t) = hX (ιT t) :=
            congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hsq.symm) t
          rw [hsq_t, ← hxu]
        have ht_b : t ∈ moduleSupport b.module := by
          have : a.module.IsFinitePresentation := a.finitePresentation
          rw [← moduleSupport_eq_of_iso e, moduleSupport_pullback hU a.module, Set.mem_preimage, hUt]
          exact hu_a
        rw [hsupp_b']
        exact ⟨t, ht_b, rfl⟩
      have hzero_src : IsZero ((Scheme.Modules.restrictFunctor W₂.ι).obj
          ((Scheme.Modules.pullback hX).obj a'.module)) :=
        isZero_restrict_of_disjoint_support W₂.ι _ (fun x hxS => x.2 (hsupp_src_sub hxS))
      exact isIso_between_isZero _ hzero_src hzero_dst
  refine ⟨asIso α, ?_⟩
  change ((pullbackBaseIso f E h).hom ≫ (Scheme.Modules.pullback hX).map a'.quotMap ≫ α :
      _ ⟶ (Scheme.Modules.pushforward ιT).obj b.module) = b'.quotMap
  apply ((Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv _ _).symm.injective
  have h1_c := (Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv_counit
    (g := ((pullbackBaseIso f E h).hom ≫ (Scheme.Modules.pullback hX).map a'.quotMap ≫ α :
      _ ⟶ (Scheme.Modules.pushforward ιT).obj b.module))
  have h2_c := (Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv_counit
    (g := (b'.quotMap : _ ⟶ (Scheme.Modules.pushforward ιT).obj b.module))
  rw [h1_c, h2_c]
  change (Scheme.Modules.pullback ιT).map
      ((pullbackBaseIso f E h).hom ≫ (Scheme.Modules.pullback hX).map a'.quotMap ≫ α) ≫ ecT.hom =
    (Scheme.Modules.pullback ιT).map b'.quotMap ≫ ecT.hom
  simp only [Functor.map_comp, Category.assoc]
  have hrhs : (Scheme.Modules.pullback ιT).map b'.quotMap ≫ ecT.hom =
      (openRestrictBaseIso ι f E T).inv ≫ b.quotMap := by
    dsimp only [ecT, asIso_hom, b', quotPushforwardRep]
    exact adj_map_homEquiv_counit ιT _
  have hα_counit : (Scheme.Modules.pullback ιT).map α ≫ ecT.hom = e_sq.hom := by
    dsimp only [ecT, asIso_hom, α]
    exact adj_map_homEquiv_counit ιT _
  rw [hα_counit, hrhs]
  apply (cancel_epi (openRestrictBaseIso ι f E T).hom).mp
  rw [Iso.hom_inv_id_assoc]
  dsimp only [e_sq]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  have hnat1 := (Scheme.Modules.pullbackComp ιT hX).hom.naturality a'.quotMap
  have hnat2 := (Scheme.Modules.pullbackCongr hsq).hom.naturality a'.quotMap
  have hnat3 := (Scheme.Modules.pullbackComp hU ιS).inv.naturality a'.quotMap
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 hnat3
  rw [← Category.assoc ((Scheme.Modules.pullback ιT).map ((Scheme.Modules.pullback hX).map a'.quotMap)),
    hnat1, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback (ιT ≫ hX)).map a'.quotMap),
    hnat2, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback (hU ≫ ιS)).map a'.quotMap),
    hnat3, Category.assoc]
  have hcoh := openRestrict_pullbackBase_coherence ι f E h
  change (openRestrictBaseIso ι f E T).hom ≫ (Scheme.Modules.pullback ιT).map (pullbackBaseIso f E h).hom ≫
    (Scheme.Modules.pullbackComp ιT hX).hom.app _ ≫ (Scheme.Modules.pullbackCongr hsq).hom.app _ ≫
    (Scheme.Modules.pullbackComp hU ιS).inv.app _ =
    (pullbackBaseIso (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) h).hom ≫
      (Scheme.Modules.pullback hU).map (openRestrictBaseIso ι f E S').hom at hcoh
  have hcoh' := congrArg (· ≫ ((Scheme.Modules.pullback hU).map ((Scheme.Modules.pullback ιS).map a'.quotMap) ≫
      (Scheme.Modules.pullback hU).map ecS.hom ≫ e.hom)) hcoh
  simp only [Category.assoc] at hcoh' ⊢
  rw [hcoh']
  have ha_counit : (Scheme.Modules.pullback ιS).map a'.quotMap ≫ ecS.hom =
      (openRestrictBaseIso ι f E S').inv ≫ a.quotMap := by
    dsimp only [ecS, asIso_hom, a', quotPushforwardRep]
    exact adj_map_homEquiv_counit ιS _
  rw [← Category.assoc ((Scheme.Modules.pullback hU).map ((Scheme.Modules.pullback ιS).map a'.quotMap)),
    ← Functor.map_comp, ha_counit, Functor.map_comp, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback hU).map (openRestrictBaseIso ι f E S').hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact he

/-! ### Section 6: Open subfunctor representability and main theorem -/

private noncomputable def quotBaseChangeRep {X S : Scheme.{u}} (f : X ⟶ S) (E : X.Modules)
    {T V : Over S} (h : T ⟶ V) (a : QuotRep f E V) : QuotRep f E T :=
  { module := (Scheme.Modules.pullback (baseChangeMap f h)).obj a.module
    quotMap := (pullbackBaseIso f E h).hom ≫ (Scheme.Modules.pullback (baseChangeMap f h)).map a.quotMap
    epi := by
      have : (Scheme.Modules.pullback (baseChangeMap f h)).IsLeftAdjoint :=
        (Scheme.Modules.pullbackPushforwardAdjunction (baseChangeMap f h)).isLeftAdjoint
      have : Epi a.quotMap := a.epi
      have : Epi ((Scheme.Modules.pullback (baseChangeMap f h)).map a.quotMap) :=
        Functor.map_epi _ a.quotMap
      infer_instance
    finitePresentation := by
      have : a.module.IsFinitePresentation := a.finitePresentation
      exact isFinitePresentation_pullback (baseChangeMap f h) a.module
    flat := by
      have : a.module.IsFinitePresentation := a.finitePresentation
      have : a.module.IsQuasicoherent := isQuasicoherent_of_isFinitePresentation a.module
      have : ((Scheme.Modules.pullback (baseChangeMap f h)).obj a.module).IsFinitePresentation :=
        isFinitePresentation_pullback (baseChangeMap f h) a.module
      have : ((Scheme.Modules.pullback (baseChangeMap f h)).obj a.module).IsQuasicoherent :=
        isQuasicoherent_of_isFinitePresentation _
      exact isFlatOver_pullback (isPullback_baseChangeMap f h) a.module a.flat
    properSupport := by
      let hX := baseChangeMap f h
      let fV := pullback.snd f V.hom
      let fT := pullback.snd f T.hom
      have hpb : IsPullback hX fT fV h.left := isPullback_baseChangeMap f h
      obtain ⟨Z, j, hj_cl, hj_rng, hj_prop⟩ := a.properSupport
      have : IsClosedImmersion j := hj_cl
      have : IsProper (j ≫ fV) := hj_prop
      let ZT := pullback j hX
      let jT : ZT ⟶ pullback f T.hom := pullback.snd j hX
      have : IsClosedImmersion jT := inferInstance
      have hpb_j : IsPullback (pullback.fst j hX) (jT ≫ fT) (j ≫ fV) h.left :=
        (IsPullback.of_hasPullback j hX).paste_vert hpb
      have : IsProper (jT ≫ fT) := MorphismProperty.of_isPullback hpb_j inferInstance
      have : a.module.IsFinitePresentation := a.finitePresentation
      have hrange_jT : Set.range jT = moduleSupport ((Scheme.Modules.pullback hX).obj a.module) := by
        rw [Scheme.Pullback.range_snd, hj_rng, moduleSupport_pullback hX a.module]
      exact ⟨ZT, jT, inferInstance, hrange_jT, inferInstance⟩ }

set_option maxHeartbeats 800000 in
private lemma openSubfunctor_property {U X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] (ι : U ⟶ X) [IsOpenImmersion ι] (E : X.Modules)
    (V : Over S) (ξ : QuotSet f E V) :
    ∃ V' : V.left.Opens,
      ∀ (T : Over S) (h : T ⟶ V),
        ∃ ξT : QuotSet f E T,
          IsQuotPullback f E h ξ ξT ∧
          (ξT ∈ Set.range (quotMapPhi f ι E T) ↔ Set.range h.left ⊆ (V' : Set V.left)) := by
  refine Quotient.inductionOn ξ fun a => ?_
  let ιV := openBaseChange ι f V
  let fV := pullback.snd f V.hom
  have : IsOpenImmersion ιV := isOpenImmersion_openBaseChange ι f V
  have : IsProper fV :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f V.hom) inferInstance
  obtain ⟨Z, j, hj_cl, hj_rng, _⟩ := a.properSupport
  have : IsClosedImmersion j := hj_cl
  have hclosed_supp : IsClosed (moduleSupport a.module) := hj_rng ▸ j.isClosedMap.isClosed_range
  let ZG := moduleSupport a.module ∩ (Set.range ιV)ᶜ
  have hZG_closed : IsClosed ZG := hclosed_supp.inter ιV.isOpenEmbedding.isOpen_range.isClosed_compl
  have hfVZG_closed : IsClosed (fV '' ZG) := fV.isClosedMap ZG hZG_closed
  let V' : V.left.Opens := ⟨(fV '' ZG)ᶜ, hfVZG_closed.isOpen_compl⟩
  refine ⟨V', fun T h => ?_⟩
  let aT := quotBaseChangeRep f E h a
  let ξT : QuotSet f E T := Quotient.mk (quotSetoid f E T) aT
  refine ⟨ξT, ⟨Iso.refl aT.module, by simp [aT, quotBaseChangeRep, Category.comp_id]⟩, ?_⟩
  let hX := baseChangeMap f h
  let fT := pullback.snd f T.hom
  let ιT := openBaseChange ι f T
  have : IsOpenImmersion ιT := isOpenImmersion_openBaseChange ι f T
  have hpb : IsPullback hX fT fV h.left := isPullback_baseChangeMap f h
  have : a.module.IsFinitePresentation := a.finitePresentation
  have hsupp_aT : moduleSupport aT.module = hX ⁻¹' moduleSupport a.module :=
    moduleSupport_pullback hX a.module
  have hrange_openBC : ∀ (S' : Over S),
      Set.range (openBaseChange ι f S') = (pullback.fst f S'.hom) ⁻¹' Set.range ι := by
    intro S'
    have hpbS' := isPullback_openBaseChange ι f S'
    let ePB := hpbS'.isoPullback
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have hfac : openBaseChange ι f S' ≫ pullback.fst f S'.hom = pullback.fst (ι ≫ f) S'.hom ≫ ι :=
        pullback.lift_fst _ _ _
      exact ⟨pullback.fst (ι ≫ f) S'.hom t,
        congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hfac.symm) t⟩
    · intro hy
      have hy' : y ∈ Set.range (pullback.snd ι (pullback.fst f S'.hom)) := by
        rw [Scheme.Pullback.range_snd]; exact hy
      obtain ⟨z, rfl⟩ := hy'
      exact ⟨ePB.inv z, congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hpbS'.isoPullback_inv_snd) z⟩
  have hpre_ιV : hX ⁻¹' Set.range ιV = Set.range ιT := by
    rw [hrange_openBC V, hrange_openBC T]
    ext y
    change pullback.fst f V.hom (hX y) ∈ Set.range ι ↔ pullback.fst f T.hom y ∈ Set.range ι
    have hfac : hX ≫ pullback.fst f V.hom = pullback.fst f T.hom := pullback.lift_fst _ _ _
    have hfst : pullback.fst f V.hom (hX y) = pullback.fst f T.hom y :=
      congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hfac) y
    rw [hfst]
  have heq1 : moduleSupport aT.module ⊆ Set.range ιT ↔ Set.range h.left ⊆ (V' : Set V.left) := by
    constructor
    · intro hsub v hv
      obtain ⟨t, rfl⟩ := hv
      intro hmem
      obtain ⟨x, ⟨hx_supp, hx_nιV⟩, hfx⟩ := hmem
      let ePB := hpb.isoPullback
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x t hfx
      let y := ePB.inv z
      have hy_hX : hX y = x := by
        have := congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hpb.isoPullback_inv_fst) z
        exact this.trans hz1
      have hy_supp : y ∈ moduleSupport aT.module := by
        rw [hsupp_aT, Set.mem_preimage, hy_hX]; exact hx_supp
      have hy_ιT : y ∈ Set.range ιT := hsub hy_supp
      rw [← hpre_ιV, Set.mem_preimage, hy_hX] at hy_ιT
      exact hx_nιV hy_ιT
    · intro hsub y hy
      rw [← hpre_ιV, Set.mem_preimage]
      by_contra hny
      have hx_ZG : hX y ∈ ZG := ⟨by rwa [hsupp_aT, Set.mem_preimage] at hy, hny⟩
      have hfV_eq : fV (hX y) = h.left (fT y) :=
        congr_fun (congr_arg (fun m : _ ⟶ _ => (m : _ → _)) hpb.w) y
      have hmem_img : h.left (fT y) ∈ fV '' ZG := ⟨hX y, hx_ZG, hfV_eq⟩
      exact hsub ⟨fT y, rfl⟩ hmem_img
  rw [← heq1]
  constructor
  · rintro ⟨η, hη⟩
    refine Quotient.inductionOn η (fun b hη => ?_) hη
    obtain ⟨e, _⟩ := Quotient.exact hη
    rw [← moduleSupport_eq_of_iso e]
    have hcl : IsClosed (ιT '' moduleSupport b.module) :=
      isClosed_pushforward_support f ι E T b
    rw [show moduleSupport (quotPushforwardRep f ι E T b).module = ιT '' moduleSupport b.module from
      moduleSupport_pushforward_of_closed ιT b.module hcl]
    exact Set.image_subset_range _ _
  · intro hsub
    let bMod : (pullback (ι ≫ f) T.hom).Modules := (Scheme.Modules.pullback ιT).obj aT.module
    let bQuot : (Scheme.Modules.pullback (pullback.fst (ι ≫ f) T.hom)).obj
        ((Scheme.Modules.restrictFunctor ι).obj E) ⟶ bMod :=
      (openRestrictBaseIso ι f E T).hom ≫ (Scheme.Modules.pullback ιT).map aT.quotMap
    have : (Scheme.Modules.pullback ιT).IsLeftAdjoint :=
      (Scheme.Modules.pullbackPushforwardAdjunction ιT).isLeftAdjoint
    have : Epi aT.quotMap := aT.epi
    have : Epi ((Scheme.Modules.pullback ιT).map aT.quotMap) := Functor.map_epi _ aT.quotMap
    have : Epi bQuot := inferInstance
    have : aT.module.IsFinitePresentation := aT.finitePresentation
    have : bMod.IsFinitePresentation := isFinitePresentation_pullback ιT aT.module
    have hιT_snd : ιT ≫ fT = pullback.snd (ι ≫ f) T.hom := pullback.lift_snd _ _ _
    have hb_flat : IsFlatOver (pullback.snd (ι ≫ f) T.hom) bMod := by
      rw [← hιT_snd]
      exact isFlatOver_pullback_openImmersion ιT fT aT.module aT.flat
    obtain ⟨ZT, jT, hjT_cl, hjT_rng, hjT_prop⟩ := aT.properSupport
    have : IsClosedImmersion jT := hjT_cl
    have : IsProper (jT ≫ fT) := hjT_prop
    let jU : ZT ⟶ pullback (ι ≫ f) T.hom :=
      IsOpenImmersion.lift ιT jT (hjT_rng.symm ▸ hsub)
    have hjU_fac : jU ≫ ιT = jT := IsOpenImmersion.lift_fac ιT jT _
    have : IsClosedImmersion (jU ≫ ιT) := by rw [hjU_fac]; exact hjT_cl
    have : IsClosedImmersion jU := IsClosedImmersion.of_comp jU ιT
    have : IsProper (jU ≫ pullback.snd (ι ≫ f) T.hom) := by
      rw [← hιT_snd, ← Category.assoc, hjU_fac]; exact hjT_prop
    have hjU_rng : Set.range jU = moduleSupport bMod := by
      ext u
      rw [moduleSupport_pullback ιT aT.module, Set.mem_preimage, ← hjT_rng, ← hjU_fac]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, ιT.isOpenEmbedding.injective hz⟩
    let b : QuotRep (ι ≫ f) ((Scheme.Modules.restrictFunctor ι).obj E) T :=
      ⟨bMod, bQuot, inferInstance, inferInstance, hb_flat,
        ⟨ZT, jU, inferInstance, hjU_rng, inferInstance⟩⟩
    refine ⟨Quotient.mk (quotSetoid _ _ T) b, ?_⟩
    apply Quotient.sound
    let η_unit : aT.module ⟶ (Scheme.Modules.pushforward ιT).obj bMod :=
      (Scheme.Modules.pullbackPushforwardAdjunction ιT).unit.app aT.module
    have hη_iso : IsIso η_unit := by
      have hclosed_aT : IsClosed (moduleSupport aT.module) := hjT_rng ▸ jT.isClosedMap.isClosed_range
      let W₁ : (pullback f T.hom).Opens := ιT.opensRange
      let W₂ : (pullback f T.hom).Opens := ⟨(moduleSupport aT.module)ᶜ, hclosed_aT.isOpen_compl⟩
      have hcov : W₁ ⊔ W₂ = ⊤ := by
        ext x
        change x ∈ (W₁ : Set _) ∨ x ∈ (W₂ : Set _) ↔ True; simp only [iff_true]
        by_cases hx : x ∈ moduleSupport aT.module
        · left; exact hsub hx
        · right; exact hx
      refine @isIso_of_openCover _ _ _ η_unit W₁ W₂ hcov ?_ ?_
      · let eW₁ : pullback (ι ≫ f) T.hom ≅ W₁.toScheme :=
          IsOpenImmersion.isoOfRangeEq ιT W₁.ι (by rw [Scheme.Opens.range_ι]; rfl)
        have heW₁_comp : eW₁.hom ≫ W₁.ι = ιT := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
        have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction ιT).counit.app bMod) :=
          isIso_pullbackPushforward_counit ιT bMod
        have htri : (Scheme.Modules.pullback ιT).map η_unit ≫
            (Scheme.Modules.pullbackPushforwardAdjunction ιT).counit.app bMod = 𝟙 bMod :=
          (Scheme.Modules.pullbackPushforwardAdjunction ιT).left_triangle_components aT.module
        have : IsIso ((Scheme.Modules.pullback ιT).map η_unit) := by
          have : IsIso ((Scheme.Modules.pullback ιT).map η_unit ≫
              (Scheme.Modules.pullbackPushforwardAdjunction ιT).counit.app bMod) := by
            rw [htri]; infer_instance
          exact IsIso.of_isIso_comp_right ((Scheme.Modules.pullback ιT).map η_unit)
            ((Scheme.Modules.pullbackPushforwardAdjunction ιT).counit.app bMod)
        have hW₁_eq : eW₁.inv ≫ ιT = W₁.ι := by
          rw [← heW₁_comp, ← Category.assoc, eW₁.inv_hom_id, Category.id_comp]
        let eW₁_fun : Scheme.Modules.restrictFunctor W₁.ι ≅
            Scheme.Modules.pullback ιT ⋙ Scheme.Modules.pullback eW₁.inv :=
          Scheme.Modules.restrictFunctorIsoPullback W₁.ι ≪≫
            Scheme.Modules.pullbackCongr hW₁_eq.symm ≪≫
            (Scheme.Modules.pullbackComp eW₁.inv ιT).symm
        have hnat := eW₁_fun.hom.naturality η_unit
        dsimp only [Functor.comp_map] at hnat
        have hEq : (Scheme.Modules.restrictFunctor W₁.ι).map η_unit =
            (eW₁_fun.hom.app _) ≫
              (Scheme.Modules.pullback eW₁.inv).map ((Scheme.Modules.pullback ιT).map η_unit) ≫
              (eW₁_fun.inv.app _) := by
          rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
        rw [hEq]; infer_instance
      · have hzero_src : IsZero ((Scheme.Modules.restrictFunctor W₂.ι).obj aT.module) :=
          isZero_restrict_of_disjoint_support W₂.ι aT.module (fun x hxS => x.2 hxS)
        have hsupp_dst : moduleSupport ((Scheme.Modules.pushforward ιT).obj bMod) =
            moduleSupport aT.module := by
          have himg : ιT '' moduleSupport bMod = moduleSupport aT.module := by
            rw [← hjU_rng, ← hjT_rng, ← hjU_fac, range_comp_scheme]
          exact (moduleSupport_pushforward_of_closed ιT bMod (himg.symm ▸ hclosed_aT)).trans himg
        have hzero_dst : IsZero ((Scheme.Modules.restrictFunctor W₂.ι).obj
            ((Scheme.Modules.pushforward ιT).obj bMod)) :=
          isZero_restrict_of_disjoint_support W₂.ι _ (fun x hxS => x.2 (hsupp_dst ▸ hxS))
        exact isIso_between_isZero _ hzero_src hzero_dst
    have hη_quot : aT.quotMap ≫ η_unit = (quotPushforwardRep f ι E T b).quotMap := by
      change aT.quotMap ≫ (Scheme.Modules.pullbackPushforwardAdjunction ιT).unit.app aT.module =
        (Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv _ _
          ((openRestrictBaseIso ι f E T).inv ≫
            (openRestrictBaseIso ι f E T).hom ≫ (Scheme.Modules.pullback ιT).map aT.quotMap)
      rw [Iso.inv_hom_id_assoc, (Scheme.Modules.pullbackPushforwardAdjunction ιT).homEquiv_unit]
      exact (Scheme.Modules.pullbackPushforwardAdjunction ιT).unit.naturality aT.quotMap
    let eη := @asIso _ _ _ _ η_unit hη_iso
    refine ⟨eη.symm, ?_⟩
    calc (quotPushforwardRep f ι E T b).quotMap ≫ eη.symm.hom
        = (aT.quotMap ≫ η_unit) ≫ eη.inv := by rw [← hη_quot]; rfl
      _ = aT.quotMap ≫ (eη.hom ≫ eη.inv) := Category.assoc _ _ _
      _ = aT.quotMap := by rw [eη.hom_inv_id, Category.comp_id]

end OMA.P_mo_335812

theorem OMA.solution : type_of% @OMA.S_mo_335812.main := by
  intro U X S _ _ f _ ι _ E
  refine ⟨fun S' _ => OMA.P_mo_335812.quotMapPhi f ι E S',
    fun S' _ => OMA.P_mo_335812.quotMapPhi_injective f ι E S',
    fun S' _ η => OMA.P_mo_335812.quotMapPhi_isQuotRestriction f ι E S' η,
    fun T S' _ _ h η ζ hpb => OMA.P_mo_335812.quotMapPhi_natural f ι E T S' h η ζ hpb,
    fun V _ ξ => ?_⟩
  obtain ⟨V', hV'⟩ := OMA.P_mo_335812.openSubfunctor_property f ι E V ξ
  exact ⟨V', fun T _ h => hV' T h⟩
