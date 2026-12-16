import OMAStatements.S_mo_56833

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open OMA.S_mo_56833

namespace OMA.P_mo_56833

universe u

def pointOpen (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) : Opens X.toTopCat :=
  ⟨{x}, isOpen_discrete _⟩

def pointSpace (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) :
    LocallyRingedSpace.{u} :=
  X.restrict (Opens.isOpenEmbedding (pointOpen X x))

def pointInclusion (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) :
    pointSpace X x ⟶ X :=
  X.ofRestrict (Opens.isOpenEmbedding (pointOpen X x))

def point (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) : pointSpace X x :=
  ⟨x, rfl⟩

lemma point_eq (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X)
    (z : pointSpace X x) : z = point X x :=
  Subtype.ext z.property

lemma pointInclusion_apply (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) :
    (pointInclusion X x).base (point X x) = x := rfl

noncomputable def pointCofan (X : LocallyRingedSpace.{u}) [DiscreteTopology X] :
    Cofan (pointSpace X) :=
  LocallyRingedSpace.coproductCofan (Discrete.functor (pointSpace X))

lemma pointCofan_exists (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (z : (pointCofan X).pt) :
    ∃ x : X, ((pointCofan X).inj x).base (point X x) = z := by
  obtain ⟨x, y, hy⟩ := SheafedSpace.colimit_exists_rep
    (Discrete.functor (pointSpace X) ⋙ LocallyRingedSpace.forgetToSheafedSpace) z
  refine ⟨x.as, ?_⟩
  change ((pointCofan X).inj x.as).base y = z at hy
  rwa [point_eq X x.as y] at hy

noncomputable def joinPoints (X : LocallyRingedSpace.{u}) [DiscreteTopology X] :
    (pointCofan X).pt ⟶ X :=
  (LocallyRingedSpace.coproductCofanIsColimit (Discrete.functor (pointSpace X))).desc
    (Cofan.mk X (pointInclusion X))

lemma joinPoints_fac (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) :
    (pointCofan X).inj x ≫ joinPoints X = pointInclusion X x :=
  (LocallyRingedSpace.coproductCofanIsColimit (Discrete.functor (pointSpace X))).fac
    (Cofan.mk X (pointInclusion X)) ⟨x⟩

lemma joinPoints_apply (X : LocallyRingedSpace.{u}) [DiscreteTopology X] (x : X) :
    (joinPoints X).base (((pointCofan X).inj x).base (point X x)) = x := by
  change (((pointCofan X).inj x) ≫ joinPoints X).base (point X x) = x
  rw [joinPoints_fac, pointInclusion_apply]

lemma joinPoints_isIso (X : LocallyRingedSpace.{u}) [DiscreteTopology X] :
    IsIso (joinPoints X) := by
  have inj : Function.Injective (joinPoints X).base := by
    intro z w h
    obtain ⟨x, rfl⟩ := pointCofan_exists X z
    obtain ⟨y, rfl⟩ := pointCofan_exists X w
    rw [joinPoints_apply, joinPoints_apply] at h
    subst y
    rfl
  have surj : Function.Surjective (joinPoints X).base :=
    fun x => ⟨_, joinPoints_apply X x⟩
  have baseOpen : IsOpenEmbedding (joinPoints X).base :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨(joinPoints X).base.hom.continuous, inj, fun _ _ => @isOpen_discrete X _ ‹_› _⟩
  let stalks (z : (pointCofan X).pt) : IsIso ((joinPoints X).stalkMap z) := by
    obtain ⟨x, rfl⟩ := pointCofan_exists X z
    let j := (pointCofan X).inj x
    let q := point X x
    have hj : IsIso (j.toHom.stalkMap q) := by
      change IsIso ((colimit.ι
        (Discrete.functor (pointSpace X) ⋙ LocallyRingedSpace.forgetToSheafedSpace)
        (Discrete.mk x)).hom.stalkMap q)
      exact SheafedSpace.IsOpenImmersion.stalk_iso
        (colimit.ι (Discrete.functor (pointSpace X) ⋙ LocallyRingedSpace.forgetToSheafedSpace)
          (Discrete.mk x)) q
    have hcomp : IsIso ((j.toHom ≫ (joinPoints X).toHom :
        (pointSpace X x).toPresheafedSpace ⟶ X.toPresheafedSpace).stalkMap q) := by
      rw [show (j.toHom ≫ (joinPoints X).toHom :
          (pointSpace X x).toPresheafedSpace ⟶ X.toPresheafedSpace) =
          (pointInclusion X x).toHom from
        congrArg LocallyRingedSpace.Hom.toHom (joinPoints_fac X x)]
      change IsIso ((X.ofRestrict (Opens.isOpenEmbedding (pointOpen X x))).stalkMap q)
      exact LocallyRingedSpace.ofRestrict_stalkMap_isIso X
        (Opens.isOpenEmbedding (pointOpen X x)) q
    rw [PresheafedSpace.stalkMap.comp] at hcomp
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      ((joinPoints X).stalkMap (j.base q)) (j.stalkMap q) hj hcomp
  let : LocallyRingedSpace.IsOpenImmersion (joinPoints X) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ baseOpen
  let : Epi (joinPoints X).base := (TopCat.epi_iff_surjective _).mpr surj
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

lemma exists_collapse (X : LocallyRingedSpace.{u}) [DiscreteTopology X]
    (p : X) (f : X ⟶ X) (hf : ∀ x : X, x = p ∨ f.base x = p) :
    ∃ g : X ⟶ X, ∀ x : X, g.base x = p := by
  classical
  let inc (x : X) : pointSpace X x ⟶ X :=
    if x = p then pointInclusion X x else pointInclusion X x ≫ f
  let g₀ : (pointCofan X).pt ⟶ X := (LocallyRingedSpace.coproductCofanIsColimit
    (Discrete.functor (pointSpace X))).desc (Cofan.mk X inc)
  let := joinPoints_isIso X
  let g := inv (joinPoints X) ≫ g₀
  refine ⟨g, fun x => ?_⟩
  have h : pointInclusion X x ≫ g = inc x := by
    rw [← joinPoints_fac X x]
    dsimp only [g]
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact (LocallyRingedSpace.coproductCofanIsColimit
      (Discrete.functor (pointSpace X))).fac (Cofan.mk X inc) (Discrete.mk x)
  have hx := congrArg (fun k : pointSpace X x ⟶ X => k.base (point X x)) h
  change g.base x = (inc x).base (point X x) at hx
  rw [hx]
  obtain hxp | hxp := hf x
  · simp only [inc, if_pos hxp]
    exact hxp
  · by_cases h : x = p
    · simpa only [inc, if_pos h, pointInclusion_apply] using h
    · simp only [inc, if_neg h]
      exact hxp

abbrev twoTop : TopCat.{u} := TopCat.of (ULift.{u} Bool)

abbrev two : FiniteZeroSymp.{u} :=
  ⟨⟨twoTop⟩, inferInstanceAs (Finite (ULift.{u} Bool)),
    inferInstanceAs (DiscreteTopology (ULift.{u} Bool))⟩

def swap : twoTop.{u} ≅ twoTop.{u} :=
  TopCat.isoOfHomeo
    { toEquiv :=
        { toFun := fun x => ⟨!x.down⟩
          invFun := fun x => ⟨!x.down⟩
          left_inv := by rintro ⟨⟨⟩⟩ <;> rfl
          right_inv := by rintro ⟨⟨⟩⟩ <;> rfl }
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

def flip : two.{u} ⟶ two.{u} :=
  ⟨⟨swap⟩⟩

end OMA.P_mo_56833

open OMA.P_mo_56833

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56833.main) := by
  rintro ⟨F, hFull, _, ⟨e⟩⟩
  let X := F.obj two
  let t : X ≃ₜ ULift Bool := TopCat.homeoOfIso (e.app two)
  let : DiscreteTopology X := t.symm.discreteTopology
  let p : X := t.symm ⟨false⟩
  let q : X := t.symm ⟨true⟩
  have step (x : X) : t ((F.map flip).base x) = swap.hom (t x) := by
    exact ConcreteCategory.congr_hom (e.hom.naturality flip) x
  have hCover (x : X) : x = p ∨ (F.map flip).base x = p := by
    have ht : t x = ⟨false⟩ ∨ t x = ⟨true⟩ := by
      rcases t x with ⟨⟨⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ht with h | h
    · exact Or.inl (t.injective (h.trans (t.apply_symm_apply _).symm))
    · right
      apply t.injective
      rw [step, h]
      exact (t.apply_symm_apply _).symm
  obtain ⟨g, hg⟩ := exists_collapse X p (F.map flip) hCover
  let : F.Full := hFull
  let a := F.preimage g
  have ha : IsIso a := (finiteDiscrete.isoMk (asIso a.hom)).isIso_hom
  have : IsIso (LocallyRingedSpace.forgetToTop.map g) := by
    rw [← F.map_preimage g]
    infer_instance
  have inj : Function.Injective g.base :=
    (TopCat.homeoOfIso (asIso (LocallyRingedSpace.forgetToTop.map g))).injective
  have hpq : p = q := inj ((hg p).trans (hg q).symm)
  have he : t (t.symm ⟨false⟩) = t (t.symm ⟨true⟩) := congrArg (fun x : X => t x) hpq
  rw [t.apply_symm_apply, t.apply_symm_apply] at he
  exact Bool.false_ne_true (congrArg ULift.down he)
