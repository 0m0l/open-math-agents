import OMAStatements.S_mo_268135
import Mathlib

-- Problem: mo-268135
-- Upstream: https://mathoverflow.net/questions/268135
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory TopologicalSpace TopCat
open AlgebraicGeometry
open scoped AlgebraicGeometry


namespace OMA.Aux_mo_268135

open OMA.S_mo_268135
open TopCat.Presheaf

universe u

theorem stalkPushforward_natural {A B : TopCat.{u}} (f : A ⟶ B)
    {F G : A.Presheaf CommRingCat.{u}} (a : F ⟶ G) (x : A) :
    (stalkFunctor CommRingCat (f x)).map ((pushforward CommRingCat f).map a) ≫
        G.stalkPushforward CommRingCat f x =
      F.stalkPushforward CommRingCat f x ≫ (stalkFunctor CommRingCat x).map a := by
  apply stalk_hom_ext
  intro U hx
  erw [stalkFunctor_map_germ_assoc, stalkPushforward_germ, stalkPushforward_germ_assoc,
    stalkFunctor_map_germ]
  rfl

theorem inclusionStalkIso (X : Scheme) (S : Set X) (x : TopCat.of S) :
    IsIso ((inclusionData X S).stalkMap x) := by
  let f := subsetToHull X S
  let F := (hull X S).presheaf
  let G := subspacePresheaf X S
  let a := toSheafify (Opens.grothendieckTopology (TopCat.of S)) G
  let P := stalkFunctor CommRingCat (f x)
  change IsIso (P.map ((pullbackPushforwardAdjunction CommRingCat f).unit.app F ≫
      (pushforward CommRingCat f).map a) ≫
    (subspaceRinged X S).presheaf.stalkPushforward CommRingCat f x)
  erw [Functor.map_comp, Category.assoc, stalkPushforward_natural, ← Category.assoc]
  change IsIso ((stalkPullbackIso CommRingCat f F x).hom ≫
    (stalkFunctor CommRingCat x).map a)
  exact IsIso.comp_isIso' (Iso.isIso_hom _)
    (stalkFunctor_map_unit_toSheafify_isIso x CommRingCat G)

theorem localize (X : Scheme) (S : Set X) : Locality X S where
  localRing x := by
    have := inclusionStalkIso X S x
    have : IsLocalRing ((hull X S).presheaf.stalk (subsetToHull X S x)) :=
      (hull X S).toLocallyRingedSpace.isLocalRing _
    exact (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv.isLocalRing
  localInclusion x := by
    have := inclusionStalkIso X S x
    exact isLocalHom_of_isIso _

theorem closedBaseIso (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (subsetToHull X S) := by
  have hs : S = ((hullIdeal X S).support : Set X) := by
    rw [hullIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hS.closure_eq.symm
  let e : S ≃ₜ (hullIdeal X S).support := Homeomorph.setCongr hs
  have he : subsetToHull X S = (TopCat.isoOfHomeo e).hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl
  rw [he]
  infer_instance

theorem sheafedIsoOfStalks {A B : SheafedSpace CommRingCat.{u}} (f : A ⟶ B)
    [IsIso f.hom.base] (h : ∀ x : A, IsIso (f.hom.stalkMap x)) : IsIso f := by
  let g : A.carrier ⟶ B.carrier := f.hom.base
  let c : B.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat g).obj A.sheaf := ⟨f.hom.c⟩
  let e := TopCat.homeoOfIso (asIso f.hom.base)
  have hcStalk (y : B.carrier) : IsIso ((stalkFunctor CommRingCat y).map c.hom) := by
    obtain ⟨x, hx⟩ := e.surjective y
    change g x = y at hx
    subst y
    have hg : Topology.IsInducing g := e.isInducing
    have hgIso : IsIso (A.presheaf.stalkPushforward CommRingCat g x) :=
      stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat hg A.presheaf x
    have hcomp : IsIso ((stalkFunctor CommRingCat (g x)).map c.hom ≫
        A.presheaf.stalkPushforward CommRingCat g x) := h x
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hgIso hcomp
  have hc : IsIso c := isIso_of_stalkFunctor_map_iso c
  have : IsIso f.hom.c := (TopCat.Sheaf.forget CommRingCat B.carrier).map_isIso c
  have : IsIso (SheafedSpace.forgetToPresheafedSpace.map f) :=
    PresheafedSpace.isIso_of_components f.hom
  exact isIso_of_reflects_iso f SheafedSpace.forgetToPresheafedSpace

theorem closedInclusionIso (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (localize X S).inclusion := by
  let i := (localize X S).inclusion
  let f := LocallyRingedSpace.forgetToSheafedSpace.map i
  have : IsIso f.hom.base := closedBaseIso X S hS
  have : IsIso f := sheafedIsoOfStalks f (inclusionStalkIso X S)
  exact isIso_of_reflects_iso i LocallyRingedSpace.forgetToSheafedSpace

noncomputable def closedOverIso {B X : Scheme} (p : X ⟶ B) (S : Set X)
    (hS : IsClosed S) :
    (localize X S).over p ≅
      (Over.post Scheme.forgetToLocallyRingedSpace).obj (hullOver p S) := by
  let e : (localize X S).space ≅ (hull X S).toLocallyRingedSpace :=
    @asIso _ _ _ _ (localize X S).inclusion (closedInclusionIso X S hS)
  exact Over.isoMk e rfl

end OMA.Aux_mo_268135

theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  open OMA.Aux_mo_268135 in
  refine ⟨localize, closedInclusionIso, ?_⟩
  intro B X Y p q S T hS hT
  exact ⟨(Iso.homCongr (closedOverIso p S hS) (closedOverIso q T hT)).trans
    ((Scheme.fullyFaithfulForgetToLocallyRingedSpace.over B).homEquiv
      (X := OMA.S_mo_268135.hullOver p S) (Y := OMA.S_mo_268135.hullOver q T)).symm⟩
