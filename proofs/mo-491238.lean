import OMAStatements.S_mo_491238

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace OMA.S_mo_491238_Proof

open OMA.S_mo_491238

universe u v w w₁ w₂

private lemma preservesEpimorphisms_of_iso {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) [F.PreservesEpimorphisms] : G.PreservesEpimorphisms where
  preserves {X Y} f hf := by
    have : Epi (F.map f) := F.map_epi f
    have hfac : G.map f = e.inv.app X ≫ F.map f ≫ e.hom.app Y := by
      rw [← e.inv.naturality_assoc f, Iso.inv_hom_id_app, Category.comp_id]
    rw [hfac]
    exact epi_comp _ _

section AdditiveFunctorLimits

variable {C : Type u} [Category.{u} C] [Preadditive C]
variable {D : Type v} [Category.{w} D] [Preadditive D]

private lemma additiveFunctor_isClosedUnderColimitsOfShape
    (J : Type w₁) [Category.{w₂} J] [HasColimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨h⟩
    refine ⟨fun {X Y f g} => ?_⟩
    have hcX : IsColimit (((evaluation C D).obj X).mapCocone h.cocone) :=
      isColimitOfPreserves ((evaluation C D).obj X) h.isColimit
    refine hcX.hom_ext fun j => ?_
    have hadd : (h.diag.obj j).Additive := h.prop_diag_obj j
    have h1 := (h.ι.app j).naturality (f + g)
    have h2 := (h.ι.app j).naturality f
    have h3 := (h.ι.app j).naturality g
    dsimp at h1 h2 h3 ⊢
    rw [← h1, hadd.map_add, Preadditive.add_comp, h2, h3, Preadditive.comp_add]

private lemma additiveFunctor_isClosedUnderLimitsOfShape
    (J : Type w₁) [Category.{w₂} J] [HasLimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨h⟩
    refine ⟨fun {X Y f g} => ?_⟩
    have hcY : IsLimit (((evaluation C D).obj Y).mapCone h.cone) :=
      isLimitOfPreserves ((evaluation C D).obj Y) h.isLimit
    refine hcY.hom_ext fun j => ?_
    have hadd : (h.diag.obj j).Additive := h.prop_diag_obj j
    have h1 := (h.π.app j).naturality (f + g)
    have h2 := (h.π.app j).naturality f
    have h3 := (h.π.app j).naturality g
    dsimp at h1 h2 h3 ⊢
    rw [h1, hadd.map_add, Preadditive.comp_add, ← h2, ← h3, Preadditive.add_comp]

private lemma additiveFunctor_containsZero [HasZeroObject D] :
    (additiveFunctor C D).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, (inferInstance : (0 : C ⥤ D).Additive)⟩

private lemma additiveFunctor_isClosedUnderKernels [HasLimitsOfShape WalkingParallelPair D] :
    (additiveFunctor C D).IsClosedUnderKernels where
  kernels_le := by
    rintro F ⟨f, k, hk, hX₁, hX₂⟩
    refine ⟨fun {X Y a b} => ?_⟩
    have hmono : Mono (k.ι.app Y) := by
      refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
      have hlim := isLimitOfPreserves ((evaluation C D).obj Y) hk
      refine hlim.hom_ext fun j => ?_
      cases j
      · exact hg
      · change g₁ ≫ (k.π.app WalkingParallelPair.one).app Y =
          g₂ ≫ (k.π.app WalkingParallelPair.one).app Y
        have hw := congrArg (fun t => t.app Y) (k.w WalkingParallelPairHom.left)
        change k.ι.app Y ≫ f.app Y = (k.π.app WalkingParallelPair.one).app Y at hw
        rw [← hw, ← Category.assoc, ← Category.assoc, hg]
    rw [← cancel_mono (k.ι.app Y)]
    have h1 := k.ι.naturality (a + b)
    have h2 := k.ι.naturality a
    have h3 := k.ι.naturality b
    rw [h1, Preadditive.add_comp, h2, h3, hX₁.map_add, Preadditive.comp_add]

private lemma additiveFunctor_isClosedUnderCokernels [HasColimitsOfShape WalkingParallelPair D] :
    (additiveFunctor C D).IsClosedUnderCokernels where
  cokernels_le := by
    rintro F ⟨f, k, hk, hX₁, hX₂⟩
    refine ⟨fun {X Y a b} => ?_⟩
    have hepi : Epi (k.π.app X) := by
      refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
      have hcolim := isColimitOfPreserves ((evaluation C D).obj X) hk
      refine hcolim.hom_ext fun j => ?_
      cases j
      · change (k.ι.app WalkingParallelPair.zero).app X ≫ g₁ =
          (k.ι.app WalkingParallelPair.zero).app X ≫ g₂
        have hw := congrArg (fun t => t.app X) (k.w WalkingParallelPairHom.left)
        change f.app X ≫ k.π.app X = (k.ι.app WalkingParallelPair.zero).app X at hw
        rw [← hw, Category.assoc, Category.assoc, hg]
      · exact hg
    rw [← cancel_epi (k.π.app X)]
    have h1 := k.π.naturality (a + b)
    have h2 := k.π.naturality a
    have h3 := k.π.naturality b
    rw [← h1, Preadditive.comp_add, ← h2, ← h3, hX₂.map_add, Preadditive.add_comp]

private lemma additiveFunctor_isClosedUnderFiniteProducts [HasFiniteProducts D] :
    (additiveFunctor C D).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    additiveFunctor_isClosedUnderLimitsOfShape (C := C) (D := D) (Discrete J)

end AdditiveFunctorLimits

section ForwardDirection

variable {C : Type u} [SmallCategory C] [Preadditive C]

private lemma additiveFunctor_nonempty_abelian :
    Nonempty (Abelian (C ⥤+ AddCommGrpCat.{u})) := by
  have := additiveFunctor_containsZero (C := C) (D := AddCommGrpCat.{u})
  have := additiveFunctor_isClosedUnderKernels (C := C) (D := AddCommGrpCat.{u})
  have := additiveFunctor_isClosedUnderCokernels (C := C) (D := AddCommGrpCat.{u})
  have := additiveFunctor_isClosedUnderFiniteProducts (C := C) (D := AddCommGrpCat.{u})
  exact ⟨inferInstance⟩

private lemma additiveFunctorHasColimits :
    HasColimitsOfSize.{u, u} (C ⥤+ AddCommGrpCat.{u}) where
  has_colimits_of_shape J _ := by
    have := additiveFunctor_isClosedUnderColimitsOfShape (C := C) (D := AddCommGrpCat.{u}) J
    exact inferInstance

private lemma additiveFunctorForgetPreservesColimits :
    PreservesColimitsOfSize.{u, u} (AdditiveFunctor.forget C AddCommGrpCat.{u}) where
  preservesColimitsOfShape {J _} := by
    have := additiveFunctor_isClosedUnderColimitsOfShape (C := C) (D := AddCommGrpCat.{u}) J
    exact inferInstance

private lemma additiveFunctorForgetPreservesEpimorphisms :
    (AdditiveFunctor.forget C AddCommGrpCat.{u}).PreservesEpimorphisms := by
  have := additiveFunctor_containsZero (C := C) (D := AddCommGrpCat.{u})
  have := additiveFunctor_isClosedUnderCokernels (C := C) (D := AddCommGrpCat.{u})
  exact ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory _

private def repObj (X : C) : C ⥤ AddCommGrpCat.{u} where
  obj Y := AddCommGrpCat.of (X ⟶ Y)
  map {Y Z} h := AddCommGrpCat.ofHom
    { toFun := fun f => f ≫ h
      map_zero' := Limits.zero_comp
      map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _ }
  map_id Y := by ext f; exact Category.comp_id f
  map_comp {Y Z W} f g := by ext h; exact (Category.assoc h f g).symm

private lemma repObj_additive (X : C) : (repObj X).Additive where
  map_add {Y Z h₁ h₂} := by
    ext f
    exact Preadditive.comp_add _ _ _ _ _ _

private def rep (X : C) : C ⥤+ AddCommGrpCat.{u} :=
  letI := repObj_additive X
  AdditiveFunctor.of (repObj X)

private noncomputable def additiveCoyonedaEquiv (X : C) (F : C ⥤+ AddCommGrpCat.{u}) :
    (rep X ⟶ F) ≃ F.obj.obj X where
  toFun α := α.hom.app X (𝟙 X)
  invFun x :=
    ObjectProperty.homMk
      { app := fun Y => AddCommGrpCat.ofHom
          { toFun := fun (f : X ⟶ Y) => (F.obj.map f) x
            map_zero' := by
              change (F.obj.map (0 : X ⟶ Y)) x = 0
              rw [F.obj.map_zero X Y]
              rfl
            map_add' := fun (f g : X ⟶ Y) => by
              change (F.obj.map (f + g)) x = (F.obj.map f) x + (F.obj.map g) x
              rw [F.obj.map_add]
              rfl }
        naturality := fun Y Z h => by
          ext (f : X ⟶ Y)
          change (F.obj.map (f ≫ h)) x = (F.obj.map h) ((F.obj.map f) x)
          rw [F.obj.map_comp]
          rfl }
  left_inv α := by
    apply ObjectProperty.hom_ext
    ext Y (f : X ⟶ Y)
    change (F.obj.map f) ((α.hom.app X) (𝟙 X)) = (α.hom.app Y) f
    have hnat := ConcreteCategory.congr_hom (α.hom.naturality f) (𝟙 X)
    change (α.hom.app Y) ((𝟙 X) ≫ f) = (F.obj.map f) ((α.hom.app X) (𝟙 X)) at hnat
    rw [Category.id_comp] at hnat
    exact hnat.symm
  right_inv x := by
    change (F.obj.map (𝟙 X)) x = x
    simp

private noncomputable def additiveCoyonedaIso (X : C) :
    coyoneda.obj (op (rep X)) ≅
      AdditiveFunctor.forget C AddCommGrpCat.{u} ⋙
        (evaluation C AddCommGrpCat.{u}).obj X ⋙
        forget AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun F => (additiveCoyonedaEquiv X F).toIso)
    (fun {F G} η => by
      ext α
      rfl)

private lemma rep_projective (X : C) : Projective (rep X) := by
  rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  have : (AdditiveFunctor.forget C AddCommGrpCat.{u}).PreservesEpimorphisms :=
    additiveFunctorForgetPreservesEpimorphisms
  have : ((evaluation C AddCommGrpCat.{u}).obj X).PreservesEpimorphisms := by
    constructor
    intro F G f hf
    exact inferInstance
  have : (forget AddCommGrpCat.{u}).PreservesEpimorphisms := by
    constructor
    intro A B f hf
    rw [epi_iff_surjective]
    exact (AddCommGrpCat.epi_iff_surjective f).1 hf
  exact preservesEpimorphisms_of_iso (additiveCoyonedaIso X).symm

private lemma rep_isFinitelyPresentable (X : C) : IsFinitelyPresentable.{u} (rep X) := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : PreservesColimitsOfSize.{u, u} (AdditiveFunctor.forget C AddCommGrpCat.{u}) :=
    additiveFunctorForgetPreservesColimits
  have : Functor.IsFinitelyAccessible.{u} (forget AddCommGrpCat.{u}) := by
    rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
    exact inferInstance
  exact Functor.isCardinalAccessible_of_natIso (additiveCoyonedaIso X).symm Cardinal.aleph0

private lemma exists_epi_from_coproduct_rep (F : C ⥤+ AddCommGrpCat.{u}) :
    ∃ (J : Type u) (idx : J → C) (c : Cofan (fun j => rep (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ F), Epi e := by
  have : HasColimitsOfSize.{u, u} (C ⥤+ AddCommGrpCat.{u}) := additiveFunctorHasColimits
  have : PreservesColimitsOfSize.{u, u} (AdditiveFunctor.forget C AddCommGrpCat.{u}) :=
    additiveFunctorForgetPreservesColimits
  let J : Type u := Σ X : C, F.obj.obj X
  let idx : J → C := fun j => j.1
  let e : (∐ fun j : J => rep (idx j)) ⟶ F :=
    Sigma.desc fun j => (additiveCoyonedaEquiv j.1 F).symm j.2
  refine ⟨J, idx, Cofan.mk (∐ fun j => rep (idx j)) (Sigma.ι _), ⟨colimit.isColimit _⟩, e, ?_⟩
  have hfe : Epi ((AdditiveFunctor.forget C AddCommGrpCat.{u}).map e) := by
    have : ∀ X : C, Epi (((AdditiveFunctor.forget C AddCommGrpCat.{u}).map e).app X) := by
      intro X
      rw [AddCommGrpCat.epi_iff_surjective]
      intro x
      let j : J := ⟨X, x⟩
      let q : rep X ⟶ ∐ fun k : J => rep (idx k) := Sigma.ι (fun k : J => rep (idx k)) j
      refine ⟨q.hom.app X (𝟙 X), ?_⟩
      have hcomp : q ≫ e = (additiveCoyonedaEquiv X F).symm x := Sigma.ι_desc _ j
      have happ_hom : (q ≫ e).hom.app X = ((additiveCoyonedaEquiv X F).symm x).hom.app X :=
        congrArg (fun t => t.hom.app X) hcomp
      have happ := ConcreteCategory.congr_hom happ_hom (𝟙 X)
      change (e.hom.app X) ((q.hom.app X) (𝟙 X)) = (F.obj.map (𝟙 X)) x at happ
      simpa using happ
    exact NatTrans.epi_of_epi_app _
  exact (AdditiveFunctor.forget C AddCommGrpCat.{u}).epi_of_epi_map hfe

private lemma additiveFunctor_hasEnoughCompactProjectives :
    HasEnoughCompactProjectives (C ⥤+ AddCommGrpCat.{u}) :=
  ⟨C, rep, fun X => ⟨rep_projective X, rep_isFinitelyPresentable X⟩,
    exists_epi_from_coproduct_rep⟩

end ForwardDirection

section EquivalenceInvariance

private lemma hasEnoughCompactProjectives_of_equivalence
    {A : Type v} [Category.{u} A] {B : Type w} [Category.{u} B]
    (e : A ≌ B) (hB : HasEnoughCompactProjectives B) :
    HasEnoughCompactProjectives A := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨ι, P, hP, hgen⟩ := hB
  refine ⟨ι, fun i => e.inverse.obj (P i), fun i => ?_, fun X => ?_⟩
  · have : Projective (P i) := (hP i).1
    have : IsFinitelyPresentable.{u} (P i) := (hP i).2
    exact ⟨inferInstance, isCardinalPresentable_of_equivalence (P i) Cardinal.aleph0 e.symm⟩
  · obtain ⟨J, idx, c, ⟨hc⟩, p, hp⟩ := hgen (e.functor.obj X)
    let c' : Cofan (fun j : J => e.inverse.obj (P (idx j))) :=
      Cofan.mk (e.inverse.obj c.pt) (fun j => e.inverse.map (c.inj j))
    have hc' : IsColimit c' := by
      let iso : Discrete.functor (fun j => P (idx j)) ⋙ e.inverse ≅
          Discrete.functor (fun j => e.inverse.obj (P (idx j))) :=
        Discrete.natIso fun _ => Iso.refl _
      refine (IsColimit.precomposeHomEquiv iso c').1 ?_
      refine IsColimit.ofIsoColimit (isColimitOfPreserves e.inverse hc) ?_
      refine Cocone.ext (Iso.refl _) ?_
      rintro ⟨j⟩
      simp [c', iso]
      rfl
    have : Epi p := hp
    have : Epi (e.inverse.map p ≫ e.unitInv.app X) := epi_comp _ _
    exact ⟨J, idx, c', ⟨hc'⟩, e.inverse.map p ≫ e.unitInv.app X, inferInstance⟩

end EquivalenceInvariance

section ConverseDirection

variable {A : Type v} [Category.{u} A] [Abelian A]

private lemma isFinitelyPresentable_zero : IsFinitelyPresentable.{u} (0 : A) := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : ((Functor.const A).obj PUnit.{u + 1}).IsCardinalAccessible Cardinal.aleph0.{u} := by
    refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩
    have h := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    have : ∀ j : J, IsIso ((((Functor.const A).obj PUnit.{u + 1}).mapCocone c).ι.app j) :=
      fun _ => by dsimp; infer_instance
    exact Functor.IsEventuallyConstantFrom.isColimitOfIsIso (i₀ := h.nonempty.some)
      (fun _ _ => by dsimp; infer_instance) _
  let iso : (Functor.const A).obj PUnit.{u + 1} ≅ coyoneda.obj (op (0 : A)) :=
    NatIso.ofComponents
      (fun X =>
        Equiv.toIso
          { toFun := fun _ => (0 : (0 : A) ⟶ X)
            invFun := fun _ => PUnit.unit
            left_inv := fun ⟨⟩ => rfl
            right_inv := fun f => (Limits.isZero_zero A).eq_of_src _ _ })
      (fun {X Y} f => by
        ext ⟨⟩
        exact (Limits.isZero_zero A).eq_of_src _ _)
  exact Functor.isCardinalAccessible_of_natIso iso Cardinal.aleph0

private lemma isFinitelyPresentable_biprod (X Y : A)
    [IsFinitelyPresentable.{u} X] [IsFinitelyPresentable.{u} Y] :
    IsFinitelyPresentable.{u} (X ⊞ Y) := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : ∀ k : Discrete WalkingPair,
      IsCardinalPresentable.{u} ((pair X Y).obj k) Cardinal.aleph0 := by
    rintro ⟨_ | _⟩ <;> dsimp <;> infer_instance
  have hK : HasCardinalLT (Arrow (Discrete WalkingPair)) Cardinal.aleph0.{u} := by
    rw [hasCardinalLT_aleph0_iff]
    exact inferInstance
  exact isCardinalPresentable_of_isColimit'
    (BinaryBiproduct.bicone X Y).toCocone
    (BinaryBiproduct.isColimit X Y) Cardinal.aleph0 hK

private lemma preadditiveCoyoneda_preservesFilteredColimits
    (X : A) [IsFinitelyPresentable.{u} X] :
    PreservesFilteredColimitsOfSize.{u, u} (preadditiveCoyoneda.obj (op X)) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op X)) :=
      isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.1 inferInstance
    have : PreservesColimitsOfShape J (coyoneda.obj (op X)) := inferInstance
    have : PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op X) ⋙ forget AddCommGrpCat.{u}) :=
      this
    have : PreservesColimitsOfShape J (forget AddCommGrpCat.{u}) := inferInstance
    have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{u}) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves
      (preadditiveCoyoneda.obj (op X)) (forget AddCommGrpCat.{u})

private lemma preadditiveCoyoneda_preservesCoproducts [HasColimitsOfSize.{u, u} A]
    (X : A) [IsFinitelyPresentable.{u} X] (α : Type u) :
    PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op X)) := by
  let F := preadditiveCoyoneda.obj (op X)
  have : PreservesFilteredColimitsOfSize.{u, u} F :=
    preadditiveCoyoneda_preservesFilteredColimits X
  have : PreservesFiniteCoproducts F := Functor.preservesFiniteCoproductsOfAdditive F
  constructor
  intro K
  let f : α → A := fun a => K.obj ⟨a⟩
  have : PreservesColimit (Discrete.functor f) F := by
    have hA := CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone f
    have hFA : IsColimit (F.mapCocone (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone f)) :=
      isColimitOfPreserves F hA
    let g : α → AddCommGrpCat.{u} := fun a => F.obj (f a)
    have hB := CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone g
    let eDiag : CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor g) ≅
        CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor f) ⋙ F :=
      NatIso.ofComponents
        (fun S => (PreservesCoproduct.iso F (fun s : S => f s.1.as)).symm)
        (fun {S T} hST => by
          dsimp [CoproductsFromFiniteFiltered.liftToFinsetObj]
          apply Sigma.hom_ext
          intro s
          simp only [Sigma.ι_desc_assoc]
          rw [ι_comp_sigmaComparison_assoc, ← F.map_comp, Sigma.ι_desc, ι_comp_sigmaComparison])
    let cB : Cocone (CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor g)) :=
      (Cocone.precompose eDiag.hom).obj
        (F.mapCocone (CoproductsFromFiniteFiltered.finiteSubcoproductsCocone f))
    have hcB : IsColimit cB := (IsColimit.precomposeHomEquiv eDiag _).2 hFA
    let isoPt : (∐ g) ≅ F.obj (∐ f) := IsColimit.coconePointUniqueUpToIso hB hcB
    have hcomp_eq : isoPt.hom = sigmaComparison F f := by
      apply Sigma.hom_ext
      intro a
      let S : Finset (Discrete α) := {⟨a⟩}
      have hS := IsColimit.comp_coconePointUniqueUpToIso_hom hB hcB S
      change (Sigma.desc (fun s : S => Sigma.ι g s.1.as)) ≫ isoPt.hom =
        (PreservesCoproduct.iso F (fun s : S => f s.1.as)).inv ≫
          F.map (Sigma.desc (fun s : S => Sigma.ι f s.1.as)) at hS
      have hpt := congrArg (fun t => Sigma.ι (fun s : S => g s.1.as) ⟨⟨a⟩, by simp [S]⟩ ≫ t) hS
      dsimp only at hpt
      rw [Sigma.ι_desc_assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc,
        ← F.map_comp, Sigma.ι_desc] at hpt
      exact hpt.trans (ι_comp_sigmaComparison F f a).symm
    have : IsIso (sigmaComparison F f) := by
      rw [← hcomp_eq]
      exact inferInstance
    exact PreservesCoproduct.of_iso_comparison F f
  let isoK : Discrete.functor f ≅ K := Discrete.natIso fun _ => Iso.refl _
  exact preservesColimit_of_iso_diagram F isoK

private noncomputable def preservesCokernel_of_preservesLimits_of_preservesEpi
    (G : A ⥤ AddCommGrpCat.{u}) [PreservesLimits G] [G.PreservesEpimorphisms]
    [G.PreservesZeroMorphisms] {E₁ E₀ : A} (f : E₁ ⟶ E₀) :
    IsColimit (G.mapCocone
      (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))) := by
  have hπ0 := Abelian.isColimitMapCoconeOfCokernelCoforkOfπ (cokernel.π f) G
  have hπ := isColimitMapCoconeCoforkEquiv' G (kernel.condition (cokernel.π f)) hπ0
  let u : E₁ ⟶ kernel (cokernel.π f) := Abelian.factorThruImage f
  haveI : Epi (G.map u) := G.map_epi u
  have huf : u ≫ kernel.ι (cokernel.π f) = f := kernel.lift_ι (cokernel.π f) f (cokernel.condition f)
  refine (isColimitMapCoconeCoforkEquiv' G (cokernel.condition f)).symm ?_
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {W} g hg => by
      have hg' : G.map (kernel.ι (cokernel.π f)) ≫ g = 0 := by
        rw [← cancel_epi (G.map u), comp_zero, ← Category.assoc, ← G.map_comp, huf]
        exact hg
      exact hπ.desc (CokernelCofork.ofπ g hg'))
    (fun {W} g hg => hπ.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one)
    (fun {W} g hg m hm => by
      have : Epi (G.map (cokernel.π f)) := G.map_epi (cokernel.π f)
      rw [← cancel_epi (G.map (cokernel.π f)), hm]
      exact (hπ.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one).symm)

section GeneratorConstruction

variable {ι : Type u} (P : ι → A)

private noncomputable def listObj : List ι → A
  | [] => 0
  | i :: l => P i ⊞ listObj l

private lemma listObj_projective (hP : ∀ i, Projective (P i)) :
    ∀ l : List ι, Projective (listObj P l)
  | [] => by
    change Projective (0 : A)
    exact inferInstance
  | i :: l => by
    have : Projective (P i) := hP i
    have : Projective (listObj P l) := listObj_projective hP l
    change Projective (P i ⊞ listObj P l)
    exact inferInstance

private lemma listObj_isFinitelyPresentable (hP : ∀ i, IsFinitelyPresentable.{u} (P i)) :
    ∀ l : List ι, IsFinitelyPresentable.{u} (listObj P l)
  | [] => isFinitelyPresentable_zero
  | i :: l => by
    have : IsFinitelyPresentable.{u} (P i) := hP i
    have : IsFinitelyPresentable.{u} (listObj P l) := listObj_isFinitelyPresentable hP l
    exact isFinitelyPresentable_biprod (P i) (listObj P l)

private noncomputable def biprodZeroLeft (X : A) : X ≅ (0 : A) ⊞ X where
  hom := biprod.inr
  inv := biprod.snd
  hom_inv_id := biprod.inr_snd
  inv_hom_id := by
    apply biprod.hom_ext'
    · exact (Limits.isZero_zero A).eq_of_src _ _
    · simp

private noncomputable def biprodZeroRight (X : A) : X ⊞ (0 : A) ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp
    · exact (Limits.isZero_zero A).eq_of_src _ _
  inv_hom_id := biprod.inl_fst

private noncomputable def listObjAppendIso :
    ∀ l₁ l₂ : List ι, listObj P (l₁ ++ l₂) ≅ listObj P l₁ ⊞ listObj P l₂
  | [], l₂ => biprodZeroLeft (listObj P l₂)
  | i :: l₁, l₂ =>
    biprod.mapIso (Iso.refl (P i)) (listObjAppendIso l₁ l₂) ≪≫
      (biprod.associator (P i) (listObj P l₁) (listObj P l₂)).symm

private noncomputable def listObjSingletonIso (i : ι) : listObj P [i] ≅ P i :=
  biprodZeroRight (P i)

private abbrev GenCat : Type u :=
  InducedCategory Aᵒᵖ (fun l : List ι => op (listObj P l))

private lemma genCatHasZeroObject : HasZeroObject (GenCat P) := by
  refine ⟨⟨[], ?_, ?_⟩⟩
  · intro l
    refine ⟨⟨⟨InducedCategory.homMk (0 : op (listObj P []) ⟶ op (listObj P l))⟩, fun f => ?_⟩⟩
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    exact (Limits.isZero_zero A).eq_of_tgt _ _
  · intro l
    refine ⟨⟨⟨InducedCategory.homMk (0 : op (listObj P l) ⟶ op (listObj P []))⟩, fun f => ?_⟩⟩
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    exact (Limits.isZero_zero A).eq_of_src _ _

private lemma genCatHasBinaryProducts : HasBinaryProducts (GenCat P) := by
  refine ⟨fun F => ?_⟩
  let l₁ : GenCat P := F.obj ⟨WalkingPair.left⟩
  let l₂ : GenCat P := F.obj ⟨WalkingPair.right⟩
  let e : listObj P (List.append l₁ l₂) ≅ listObj P l₁ ⊞ listObj P l₂ := listObjAppendIso P l₁ l₂
  let prodObj : GenCat P := List.append l₁ l₂
  let fst : prodObj ⟶ l₁ :=
    InducedCategory.homMk ((biprod.inl ≫ e.inv).op)
  let snd : prodObj ⟶ l₂ :=
    InducedCategory.homMk ((biprod.inr ≫ e.inv).op)
  have hlim : IsLimit (BinaryFan.mk fst snd) :=
    BinaryFan.IsLimit.mk _
      (fun {W} f g => InducedCategory.homMk ((e.hom ≫ biprod.desc f.hom.unop g.hom.unop).op))
      (fun {W} f g => by
        apply InducedCategory.hom_ext
        apply Quiver.Hom.unop_inj
        change (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.desc f.hom.unop g.hom.unop) = f.hom.unop
        simp)
      (fun {W} f g => by
        apply InducedCategory.hom_ext
        apply Quiver.Hom.unop_inj
        change (biprod.inr ≫ e.inv) ≫ (e.hom ≫ biprod.desc f.hom.unop g.hom.unop) = g.hom.unop
        simp)
      (fun {W} f g m h1 h2 => by
        apply InducedCategory.hom_ext
        apply Quiver.Hom.unop_inj
        change m.hom.unop = e.hom ≫ biprod.desc f.hom.unop g.hom.unop
        rw [← Iso.inv_comp_eq]
        apply biprod.hom_ext'
        · have h1' := congrArg (fun t => t.hom.unop) h1
          simpa [fst] using h1'
        · have h2' := congrArg (fun t => t.hom.unop) h2
          simpa [snd] using h2')
  have : HasLimit (pair l₁ l₂) := HasLimit.mk ⟨BinaryFan.mk fst snd, hlim⟩
  exact hasLimit_of_iso (diagramIsoPair F).symm

private lemma genCatHasFiniteBiproducts : HasFiniteBiproducts (GenCat P) := by
  have : HasZeroObject (GenCat P) := genCatHasZeroObject P
  have : HasTerminal (GenCat P) := HasZeroObject.hasTerminal
  have : HasBinaryProducts (GenCat P) := genCatHasBinaryProducts P
  have : HasFiniteProducts (GenCat P) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

private noncomputable def yonedaResObj (X : A) : GenCat P ⥤ AddCommGrpCat.{u} where
  obj l := AddCommGrpCat.of (listObj P l ⟶ X)
  map {l₁ l₂} f := AddCommGrpCat.ofHom
    { toFun := fun g => f.hom.unop ≫ g
      map_zero' := Limits.comp_zero
      map_add' := fun g₁ g₂ => Preadditive.comp_add _ _ _ _ _ _ }
  map_id l := by ext g; exact Category.id_comp g
  map_comp {l₁ l₂ l₃} f₁ f₂ := by ext g; exact Category.assoc f₂.hom.unop f₁.hom.unop g

private lemma yonedaResObj_additive (X : A) : (yonedaResObj P X).Additive where
  map_add {l₁ l₂ f₁ f₂} := by
    ext g
    change (f₁.hom.unop + f₂.hom.unop) ≫ g = f₁.hom.unop ≫ g + f₂.hom.unop ≫ g
    exact Preadditive.add_comp _ _ _ _ _ _

private noncomputable def yonedaRes : A ⥤ (GenCat P ⥤+ AddCommGrpCat.{u}) where
  obj X :=
    letI := yonedaResObj_additive P X
    AdditiveFunctor.of (yonedaResObj P X)
  map {X Y} φ :=
    ObjectProperty.homMk
      { app := fun l => AddCommGrpCat.ofHom
          { toFun := fun g => g ≫ φ
            map_zero' := Limits.zero_comp
            map_add' := fun g₁ g₂ => Preadditive.add_comp _ _ _ _ _ _ }
        naturality := fun {l₁ l₂} f => by
          ext g
          exact Category.assoc f.hom.unop g φ }
  map_id X := by
    apply ObjectProperty.hom_ext
    ext l g
    exact Category.comp_id g
  map_comp {X Y Z} φ ψ := by
    apply ObjectProperty.hom_ext
    ext l g
    exact (Category.assoc g φ ψ).symm

private lemma yonedaRes_preservesZeroMorphisms : (yonedaRes P).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ObjectProperty.hom_ext
    ext l g
    exact Limits.comp_zero

private noncomputable def yonedaResEvalIso (l : GenCat P) :
    yonedaRes P ⋙ AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u} ⋙
      (evaluation (GenCat P) AddCommGrpCat.{u}).obj l ≅
    preadditiveCoyoneda.obj (op (listObj P l)) :=
  NatIso.ofComponents
    (fun X =>
      { hom := AddCommGrpCat.ofHom
          { toFun := fun g => g
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        inv := AddCommGrpCat.ofHom
          { toFun := fun g => g
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        hom_inv_id := by ext g; rfl
        inv_hom_id := by ext g; rfl })
    (fun {X Y} φ => by ext g; rfl)

private noncomputable def yonedaResListObjIso (l : GenCat P) :
    (yonedaRes P).obj (listObj P l) ≅ rep l :=
  (additiveFunctor (GenCat P) AddCommGrpCat.{u}).isoMk
    (NatIso.ofComponents
      (fun (l' : GenCat P) =>
        { hom := AddCommGrpCat.ofHom
            { toFun := fun (g : listObj P l' ⟶ listObj P l) => InducedCategory.homMk g.op
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          inv := AddCommGrpCat.ofHom
            { toFun := fun (f : l ⟶ l') => f.hom.unop
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          hom_inv_id := by ext g; rfl
          inv_hom_id := by ext f; rfl })
      (fun {l₁ l₂} f => by
        ext g
        rfl))

private lemma yonedaRes_preservesCoproducts [HasColimitsOfSize.{u, u} A]
    (hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i)) (α : Type u) :
    PreservesColimitsOfShape (Discrete α) (yonedaRes P) := by
  have : HasColimitsOfSize.{u, u} (GenCat P ⥤+ AddCommGrpCat.{u}) := additiveFunctorHasColimits
  have := additiveFunctor_isClosedUnderColimitsOfShape (C := GenCat P) (D := AddCommGrpCat.{u})
    (Discrete α)
  have : ReflectsColimitsOfShape (Discrete α)
      (AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}) := inferInstance
  suffices PreservesColimitsOfShape (Discrete α)
      (yonedaRes P ⋙ AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}) from
    preservesColimitsOfShape_of_reflects_of_preserves _
      (AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u})
  apply preservesColimitsOfShape_of_evaluation
  intro l
  have : IsFinitelyPresentable.{u} (listObj P l) := listObj_isFinitelyPresentable P hP_comp l
  have : PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (listObj P l))) :=
    preadditiveCoyoneda_preservesCoproducts (listObj P l) α
  exact preservesColimitsOfShape_of_natIso (yonedaResEvalIso P l).symm

private lemma yonedaRes_preservesEpimorphisms
    (hP_proj : ∀ i, Projective (P i)) :
    (yonedaRes P).PreservesEpimorphisms where
  preserves {X Y} φ hφ := by
    have hforget : Epi ((AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}).map ((yonedaRes P).map φ)) := by
      have : ∀ l : GenCat P, Epi (((AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}).map
          ((yonedaRes P).map φ)).app l) := by
        intro l
        have : Projective (listObj P l) := listObj_projective P hP_proj l
        have : (preadditiveCoyoneda.obj (op (listObj P l))).PreservesEpimorphisms :=
          (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj _).1 inferInstance
        have : (yonedaRes P ⋙ AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u} ⋙
            (evaluation (GenCat P) AddCommGrpCat.{u}).obj l).PreservesEpimorphisms :=
          preservesEpimorphisms_of_iso (yonedaResEvalIso P l).symm
        exact (yonedaRes P ⋙ AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u} ⋙
          (evaluation (GenCat P) AddCommGrpCat.{u}).obj l).map_epi φ
      exact NatTrans.epi_of_epi_app _
    exact (AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}).epi_of_epi_map hforget

private noncomputable def yonedaRes_preservesCokernel
    (hP_proj : ∀ i, Projective (P i)) {E₁ E₀ : A} (f : E₁ ⟶ E₀) :
    IsColimit ((yonedaRes P).mapCocone
      (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))) := by
  haveI : HasColimitsOfSize.{u, u} (GenCat P ⥤+ AddCommGrpCat.{u}) := additiveFunctorHasColimits
  haveI := additiveFunctor_isClosedUnderColimitsOfShape (C := GenCat P) (D := AddCommGrpCat.{u})
    WalkingParallelPair
  haveI : ReflectsColimitsOfShape WalkingParallelPair
      (AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}) := inferInstance
  refine isColimitOfReflects (AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u}) ?_
  refine evaluationJointlyReflectsColimits _ fun l => ?_
  let G := yonedaRes P ⋙ AdditiveFunctor.forget (GenCat P) AddCommGrpCat.{u} ⋙
    (evaluation (GenCat P) AddCommGrpCat.{u}).obj l
  haveI : Projective (listObj P l) := listObj_projective P hP_proj l
  haveI : (preadditiveCoyoneda.obj (op (listObj P l))).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj _).1 inferInstance
  haveI : G.PreservesEpimorphisms := preservesEpimorphisms_of_iso (yonedaResEvalIso P l).symm
  haveI : PreservesLimits G := preservesLimits_of_natIso (yonedaResEvalIso P l).symm
  haveI : G.PreservesZeroMorphisms :=
    { map_zero := fun X Y => by
        ext g
        exact Limits.comp_zero }
  exact preservesCokernel_of_preservesLimits_of_preservesEpi G f

private lemma yonedaRes_map_bijective_on_listObj (l : GenCat P) (Z : A) :
    Function.Bijective ((yonedaRes P).map (X := listObj P l) (Y := Z)) := by
  let e : ((yonedaRes P).obj (listObj P l) ⟶ (yonedaRes P).obj Z) ≃ (listObj P l ⟶ Z) :=
    (Iso.homCongr (yonedaResListObjIso P l) (Iso.refl _)).trans
      (additiveCoyonedaEquiv l ((yonedaRes P).obj Z))
  have hleft : ∀ f : listObj P l ⟶ Z, e ((yonedaRes P).map f) = f := by
    intro f
    dsimp [e, Iso.homCongr, additiveCoyonedaEquiv, yonedaResListObjIso, yonedaRes]
    exact Category.id_comp f
  have hright : ∀ φ : (yonedaRes P).obj (listObj P l) ⟶ (yonedaRes P).obj Z,
      (yonedaRes P).map (e φ) = φ := by
    intro φ
    apply e.injective
    exact hleft (e φ)
  exact ⟨fun f g h => by rw [← hleft f, ← hleft g, h], fun φ => ⟨e φ, hright φ⟩⟩

private lemma yonedaRes_map_bijective_on_coproduct [HasColimitsOfSize.{u, u} A]
    (hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i))
    {J : Type u} (idx : J → GenCat P) (Z : A) :
    Function.Bijective
      ((yonedaRes P).map (X := ∐ fun j => listObj P (idx j)) (Y := Z)) := by
  have : PreservesColimitsOfShape (Discrete J) (yonedaRes P) :=
    yonedaRes_preservesCoproducts P hP_comp J
  let c : Cofan (fun j => listObj P (idx j)) :=
    Cofan.mk (∐ fun j => listObj P (idx j)) (Sigma.ι _)
  have hc : IsColimit ((yonedaRes P).mapCocone c) :=
    isColimitOfPreserves (yonedaRes P) (colimit.isColimit _)
  constructor
  · intro f g hfg
    apply Sigma.hom_ext
    intro j
    apply (yonedaRes_map_bijective_on_listObj P (idx j) Z).1
    rw [Functor.map_comp, Functor.map_comp, hfg]
  · intro φ
    have hex : ∀ j : J, ∃ f : listObj P (idx j) ⟶ Z,
        (yonedaRes P).map f = (yonedaRes P).map (Sigma.ι (fun k => listObj P (idx k)) j) ≫ φ :=
      fun j => (yonedaRes_map_bijective_on_listObj P (idx j) Z).2 _
    choose f hf using hex
    refine ⟨Sigma.desc f, hc.hom_ext ?_⟩
    rintro ⟨j⟩
    change (yonedaRes P).map (Sigma.ι (fun k => listObj P (idx k)) j) ≫
      (yonedaRes P).map (Sigma.desc f) =
      (yonedaRes P).map (Sigma.ι (fun k => listObj P (idx k)) j) ≫ φ
    rw [← Functor.map_comp, Sigma.ι_desc, hf j]

private lemma exists_epi_from_coproduct_listObj [HasColimitsOfSize.{u, u} A]
    (hgen : ∀ X : A, ∃ (J : Type u) (idx : J → ι) (c : Cofan (fun j => P (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ X), Epi e)
    (X : A) :
    ∃ (J : Type u) (idx : J → GenCat P) (e : (∐ fun j => listObj P (idx j)) ⟶ X), Epi e := by
  obtain ⟨J, idx, c, ⟨hc⟩, p, hp⟩ := hgen X
  let iso1 : (∐ fun j : J => P (idx j)) ≅ c.pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
  let iso2 : (∐ fun j : J => listObj P ([idx j] : GenCat P)) ≅ (∐ fun j : J => P (idx j)) :=
    HasColimit.isoOfNatIso (Discrete.natIso fun j => listObjSingletonIso P (idx j.as))
  have : Epi p := hp
  have : Epi (iso2.hom ≫ iso1.hom ≫ p) := epi_comp _ _
  exact ⟨J, fun j => [idx j], iso2.hom ≫ iso1.hom ≫ p, inferInstance⟩

private lemma yonedaRes_faithful [HasColimitsOfSize.{u, u} A]
    (hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i))
    (hgen : ∀ X : A, ∃ (J : Type u) (idx : J → ι) (c : Cofan (fun j => P (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ X), Epi e) :
    (yonedaRes P).Faithful where
  map_injective {X Z f g} hfg := by
    obtain ⟨J, idx, p, hp⟩ := exists_epi_from_coproduct_listObj P hgen X
    have : Epi p := hp
    rw [← cancel_epi p]
    apply (yonedaRes_map_bijective_on_coproduct P hP_comp idx Z).1
    rw [Functor.map_comp, Functor.map_comp, hfg]

private lemma yonedaRes_full [HasColimitsOfSize.{u, u} A]
    (hP_proj : ∀ i, Projective (P i))
    (hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i))
    (hgen : ∀ X : A, ∃ (J : Type u) (idx : J → ι) (c : Cofan (fun j => P (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ X), Epi e) :
    (yonedaRes P).Full where
  map_surjective {X Z} φ := by
    have : (yonedaRes P).PreservesEpimorphisms := yonedaRes_preservesEpimorphisms P hP_proj
    have : (yonedaRes P).PreservesZeroMorphisms := yonedaRes_preservesZeroMorphisms P
    obtain ⟨J₀, idx₀, p, hp⟩ := exists_epi_from_coproduct_listObj P hgen X
    have : Epi p := hp
    obtain ⟨J₁, idx₁, q, hq⟩ := exists_epi_from_coproduct_listObj P hgen (kernel p)
    have : Epi q := hq
    obtain ⟨h, hh⟩ := (yonedaRes_map_bijective_on_coproduct P hP_comp idx₀ Z).2
      ((yonedaRes P).map p ≫ φ)
    let d : (∐ fun j => listObj P (idx₁ j)) ⟶ (∐ fun j => listObj P (idx₀ j)) :=
      q ≫ kernel.ι p
    have hdh : d ≫ h = 0 := by
      apply (yonedaRes_map_bijective_on_coproduct P hP_comp idx₁ Z).1
      rw [Functor.map_comp, hh, ← Category.assoc, ← Functor.map_comp]
      have hdp : d ≫ p = 0 := by simp [d]
      rw [hdp, Functor.map_zero, Functor.map_zero, Limits.zero_comp]
    have hkh : kernel.ι p ≫ h = 0 := by
      rw [← cancel_epi q, comp_zero, ← Category.assoc]
      exact hdh
    let f : X ⟶ Z := Abelian.epiDesc p h hkh
    refine ⟨f, ?_⟩
    have : Epi ((yonedaRes P).map p) := (yonedaRes P).map_epi p
    rw [← cancel_epi ((yonedaRes P).map p), ← Functor.map_comp, Abelian.comp_epiDesc, hh]

private lemma yonedaRes_essSurj [HasColimitsOfSize.{u, u} A]
    (hP_proj : ∀ i, Projective (P i))
    (hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i))
    (hgen : ∀ X : A, ∃ (J : Type u) (idx : J → ι) (c : Cofan (fun j => P (idx j))),
      Nonempty (IsColimit c) ∧ ∃ (e : c.pt ⟶ X), Epi e) :
    (yonedaRes P).EssSurj where
  mem_essImage F := by
    have := additiveFunctor_containsZero (C := GenCat P) (D := AddCommGrpCat.{u})
    have := additiveFunctor_isClosedUnderKernels (C := GenCat P) (D := AddCommGrpCat.{u})
    have := additiveFunctor_isClosedUnderCokernels (C := GenCat P) (D := AddCommGrpCat.{u})
    have := additiveFunctor_isClosedUnderFiniteProducts (C := GenCat P) (D := AddCommGrpCat.{u})
    have : HasColimitsOfSize.{u, u} (GenCat P ⥤+ AddCommGrpCat.{u}) := additiveFunctorHasColimits
    have : (yonedaRes P).Full := yonedaRes_full P hP_proj hP_comp hgen
    have : (yonedaRes P).PreservesZeroMorphisms := yonedaRes_preservesZeroMorphisms P
    have hcover : ∀ G : GenCat P ⥤+ AddCommGrpCat.{u},
        ∃ (E : A) (e : (yonedaRes P).obj E ⟶ G), Epi e := by
      intro G
      obtain ⟨J, idx, c, ⟨hc⟩, p, hp⟩ := exists_epi_from_coproduct_rep G
      have : PreservesColimitsOfShape (Discrete J) (yonedaRes P) :=
        yonedaRes_preservesCoproducts P hP_comp J
      let E : A := ∐ fun j : J => listObj P (idx j)
      let iso1 : (yonedaRes P).obj E ≅ ∐ fun j : J => (yonedaRes P).obj (listObj P (idx j)) :=
        PreservesCoproduct.iso (yonedaRes P) (fun j : J => listObj P (idx j))
      let iso2 : (∐ fun j : J => (yonedaRes P).obj (listObj P (idx j))) ≅
          (∐ fun j : J => rep (idx j)) :=
        HasColimit.isoOfNatIso (Discrete.natIso fun j => yonedaResListObjIso P (idx j.as))
      let iso3 : (∐ fun j : J => rep (idx j)) ≅ c.pt :=
        IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc
      have : Epi p := hp
      have : Epi (iso1.hom ≫ iso2.hom ≫ iso3.hom ≫ p) := epi_comp _ _
      exact ⟨E, iso1.hom ≫ iso2.hom ≫ iso3.hom ≫ p, inferInstance⟩
    obtain ⟨E₀, ε, hε⟩ := hcover F
    have : Epi ε := hε
    obtain ⟨E₁, η, hη⟩ := hcover (kernel ε)
    have : Epi η := hη
    let φ : (yonedaRes P).obj E₁ ⟶ (yonedaRes P).obj E₀ := η ≫ kernel.ι ε
    obtain ⟨f, hf⟩ := (yonedaRes P).map_surjective φ
    have hφ_comp : φ ≫ ε = 0 := by simp [φ]
    have hε_coker : IsColimit (CokernelCofork.ofπ ε hφ_comp) := by
      have hker := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel ε)
      refine CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg => by
          have hg' : kernel.ι ε ≫ g = 0 := by
            rw [← cancel_epi η, comp_zero, ← Category.assoc]
            exact hg
          exact hker.desc (CokernelCofork.ofπ g hg'))
        (fun {W} g hg => hker.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one)
        (fun {W} g hg m hm => by
          rw [← cancel_epi ε, hm]
          exact (hker.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one).symm)
    have hcok_f := isColimitMapCoconeCoforkEquiv' (yonedaRes P) (cokernel.condition f)
      (yonedaRes_preservesCokernel P hP_proj f)
    have hYf_zero : φ ≫ (yonedaRes P).map (cokernel.π f) = 0 := by
      rw [← hf, ← Functor.map_comp, cokernel.condition, Functor.map_zero]
    have : (yonedaRes P).PreservesEpimorphisms := yonedaRes_preservesEpimorphisms P hP_proj
    have hcok_φ : IsColimit (CokernelCofork.ofπ ((yonedaRes P).map (cokernel.π f)) hYf_zero) := by
      refine CokernelCofork.IsColimit.ofπ _ _
        (fun {W} g hg => hcok_f.desc (CokernelCofork.ofπ g (by rw [hf]; exact hg)))
        (fun {W} g hg => hcok_f.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one)
        (fun {W} g hg m hm => by
          have : Epi ((yonedaRes P).map (cokernel.π f)) := (yonedaRes P).map_epi (cokernel.π f)
          rw [← cancel_epi ((yonedaRes P).map (cokernel.π f)), hm]
          exact (hcok_f.fac (CokernelCofork.ofπ g _) WalkingParallelPair.one).symm)
    exact ⟨cokernel f, ⟨IsColimit.coconePointUniqueUpToIso hcok_φ hε_coker⟩⟩

end GeneratorConstruction

private lemma converse_direction [HasColimitsOfSize.{u, u} A]
    (hA : HasEnoughCompactProjectives A) :
    ∃ (C : Type u) (_ : SmallCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C),
      Nonempty (A ≌ (C ⥤+ AddCommGrpCat.{u})) := by
  obtain ⟨ι, P, hP, hgen⟩ := hA
  have hP_proj : ∀ i, Projective (P i) := fun i => (hP i).1
  have hP_comp : ∀ i, IsFinitelyPresentable.{u} (P i) := fun i => (hP i).2
  have : (yonedaRes P).Full := yonedaRes_full P hP_proj hP_comp hgen
  have : (yonedaRes P).Faithful := yonedaRes_faithful P hP_comp hgen
  have : (yonedaRes P).EssSurj := yonedaRes_essSurj P hP_proj hP_comp hgen
  have : (yonedaRes P).IsEquivalence := {}
  exact ⟨GenCat P, inferInstance, inferInstance, genCatHasFiniteBiproducts P,
    ⟨(yonedaRes P).asEquivalence⟩⟩

end ConverseDirection

end OMA.S_mo_491238_Proof

theorem OMA.solution : type_of% @OMA.S_mo_491238.main := by
  constructor
  · intro C _ _ _
    exact ⟨OMA.S_mo_491238_Proof.additiveFunctor_nonempty_abelian,
      OMA.S_mo_491238_Proof.additiveFunctorHasColimits,
      OMA.S_mo_491238_Proof.additiveFunctor_hasEnoughCompactProjectives⟩
  · intro A _ _ _
    constructor
    · exact OMA.S_mo_491238_Proof.converse_direction
    · rintro ⟨C, _, _, _, ⟨e⟩⟩
      exact OMA.S_mo_491238_Proof.hasEnoughCompactProjectives_of_equivalence e
        OMA.S_mo_491238_Proof.additiveFunctor_hasEnoughCompactProjectives
