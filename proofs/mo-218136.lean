import OMAStatements.S_mo_218136

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_218136

universe u v w u' v'

private noncomputable def isInitialConstInitial {C : Type u} [Category.{v} C]
    {M : Type u'} [Category.{v'} M] [HasInitial M] :
    IsInitial ((Functor.const C).obj (⊥_ M)) :=
  IsInitial.ofUniqueHom
    (fun Y =>
      { app := fun c => initial.to (Y.obj c)
        naturality := fun _ _ _ => initial.hom_ext _ _ })
    (fun Y m => by
      ext c
      exact initial.hom_ext _ _)

private noncomputable def isInitialApp {C : Type u} [Category.{v} C]
    {M : Type u'} [Category.{v'} M] [HasInitial M] (d : C) :
    IsInitial ((⊥_ (C ⥤ M)).obj d) :=
  IsInitial.ofIso initialIsInitial
    ((initialIsInitial.uniqueUpToIso (isInitialConstInitial (C := C) (M := M))).app d).symm

private noncomputable def isInitialColimitOfIsInitial {J : Type*} [Category* J]
    {M : Type*} [Category* M] {F : J ⥤ M} [HasColimit F]
    (h : ∀ j : J, IsInitial (F.obj j)) : IsInitial (colimit F) :=
  IsInitial.ofUniqueHom
    (fun Z => colimit.desc F
      { pt := Z
        ι :=
          { app := fun j => (h j).to Z
            naturality := fun j _ _ => (h j).hom_ext _ _ } })
    (fun Z m => by
      apply colimit.hom_ext
      intro j
      exact (h j).hom_ext _ _)

private noncomputable def isTerminalConstTerminal {C : Type u} [Category.{v} C]
    {M : Type u'} [Category.{v'} M] [HasTerminal M] :
    IsTerminal ((Functor.const C).obj (⊤_ M)) :=
  IsTerminal.ofUniqueHom
    (fun Y =>
      { app := fun c => terminal.from (Y.obj c)
        naturality := fun _ _ _ => terminal.hom_ext _ _ })
    (fun Y m => by
      ext c
      exact terminal.hom_ext _ _)

private noncomputable def isTerminalApp {C : Type u} [Category.{v} C]
    {M : Type u'} [Category.{v'} M] [HasTerminal M] (d : C) :
    IsTerminal ((⊤_ (C ⥤ M)).obj d) :=
  IsTerminal.ofIso terminalIsTerminal
    ((terminalIsTerminal.uniqueUpToIso (isTerminalConstTerminal (C := C) (M := M))).app d).symm

private noncomputable def isTerminalLimitOfIsTerminal {J : Type*} [Category* J]
    {M : Type*} [Category* M] {F : J ⥤ M} [HasLimit F]
    (h : ∀ j : J, IsTerminal (F.obj j)) : IsTerminal (limit F) :=
  IsTerminal.ofUniqueHom
    (fun Z => limit.lift F
      { pt := Z
        π :=
          { app := fun j => (h j).from Z
            naturality := fun _ j' _ => (h j').hom_ext _ _ } })
    (fun Z m => by
      apply limit.hom_ext
      intro j
      exact (h j).hom_ext _ _)

private noncomputable def pushoutInrIsoOfIsIso {M : Type*} [Category* M]
    {A B C : M} (f : A ⟶ B) (g : A ⟶ C) [HasPushout f g] [IsIso f] :
    C ≅ pushout f g where
  hom := pushout.inr f g
  inv := pushout.desc (inv f ≫ g) (𝟙 C) (by simp)
  hom_inv_id := pushout.inr_desc _ _ _
  inv_hom_id := by
    apply pushout.hom_ext
    · simp only [pushout.inl_desc_assoc, Category.assoc, Category.comp_id]
      rw [← pushout.condition, IsIso.inv_hom_id_assoc]
    · rw [pushout.inr_desc_assoc, Category.id_comp, Category.comp_id]

private noncomputable def pullbackSndIsoOfIsIso {M : Type*} [Category* M]
    {B C D : M} (f : B ⟶ D) (g : C ⟶ D) [HasPullback f g] [IsIso f] :
    pullback f g ≅ C where
  hom := pullback.snd f g
  inv := pullback.lift (g ≫ inv f) (𝟙 C) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← pullback.condition_assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := pullback.lift_snd _ _ _

private noncomputable def relLatchingInitialIso {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M] [ModelCategory M]
    [HasColimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) :
    CategoryTheory.Over.mk (relLatchingMap r (initial.to X) c) ≅
      CategoryTheory.Over.mk (latchingMap r X c) := by
  have hL : IsInitial (latchingObj r (⊥_ (C ⥤ M)) c) :=
    isInitialColimitOfIsInitial (F := latchingForget r c ⋙ (⊥_ (C ⥤ M)))
      (fun d => isInitialApp ((latchingForget r c).obj d))
  have h0 : IsInitial ((⊥_ (C ⥤ M)).obj c) := isInitialApp c
  haveI : IsIso (latchingMap r (⊥_ (C ⥤ M)) c) :=
    isIso_of_isInitial hL h0 (latchingMap r (⊥_ (C ⥤ M)) c)
  let e := pushoutInrIsoOfIsIso (latchingMap r (⊥_ (C ⥤ M)) c) (latchingMapHom r (initial.to X) c)
  exact (CategoryTheory.Over.isoMk e (by
    dsimp [e, pushoutInrIsoOfIsIso, relLatchingMap]
    exact pushout.inr_desc _ _ _)).symm

private noncomputable def relMatchingTerminalIso {C : Type u} [Category.{v} C]
    {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α) {M : Type u'} [Category.{v'} M] [ModelCategory M]
    [HasLimitsOfSize.{v, max u v} M] (X : C ⥤ M) (c : C) :
    CategoryTheory.Under.mk (relMatchingMap r (terminal.from X) c) ≅
      CategoryTheory.Under.mk (matchingMap r X c) := by
  have hM : IsTerminal (matchingObj r (⊤_ (C ⥤ M)) c) :=
    isTerminalLimitOfIsTerminal (F := matchingForget r c ⋙ (⊤_ (C ⥤ M)))
      (fun d => isTerminalApp ((matchingForget r c).obj d))
  have h1 : IsTerminal ((⊤_ (C ⥤ M)).obj c) := isTerminalApp c
  haveI : IsIso (matchingMap r (⊤_ (C ⥤ M)) c) :=
    isIso_of_isTerminal h1 hM (matchingMap r (⊤_ (C ⥤ M)) c)
  let e := pullbackSndIsoOfIsIso (matchingMap r (⊤_ (C ⥤ M)) c) (matchingMapHom r (terminal.from X) c)
  exact CategoryTheory.Under.isoMk e (by
    dsimp [e, pullbackSndIsoOfIsIso, relMatchingMap]
    exact pullback.lift_snd _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_218136.main := by
  intro C _ W₁ W₂ _ _ α _ _ _ _ r M _ _ _ _ X
  have hCofResp : (cofibrations M).RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f _ => by
      rw [← cofibration_iff]; infer_instance)
  have hFibResp : (fibrations M).RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f _ => by
      rw [← fibration_iff]; infer_instance)
  refine ⟨fun c => ⟨relLatchingInitialIso r X c⟩, fun c => ⟨relMatchingTerminalIso r X c⟩, ?_, ?_⟩
  · constructor
    · intro hX c
      have hc : Cofibration (relLatchingMap r (initial.to X) c) := hX.mem c
      rw [cofibration_iff] at hc ⊢
      exact (MorphismProperty.over_iso_iff (cofibrations M) (relLatchingInitialIso r X c)).mp hc
    · intro hX
      let := reedyCategoryWithCofibrations r M
      refine ⟨fun c => ?_⟩
      have hc := hX c
      rw [cofibration_iff] at hc ⊢
      exact (MorphismProperty.over_iso_iff (cofibrations M) (relLatchingInitialIso r X c)).mpr hc
  · constructor
    · intro hX c
      have hc : Fibration (relMatchingMap r (terminal.from X) c) := hX.mem c
      rw [fibration_iff] at hc ⊢
      exact (MorphismProperty.under_iso_iff (fibrations M) (relMatchingTerminalIso r X c)).mp hc
    · intro hX
      let := reedyCategoryWithFibrations r M
      refine ⟨fun c => ?_⟩
      have hc := hX c
      rw [fibration_iff] at hc ⊢
      exact (MorphismProperty.under_iso_iff (fibrations M) (relMatchingTerminalIso r X c)).mpr hc
