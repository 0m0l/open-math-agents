import OMAStatements.S_mo_99616
open CategoryTheory CategoryTheory.Limits
universe u₁ u₂ v u w v₁

theorem OMA_Helpers.gen (C : Type u₁) [Category.{v} C] [Balanced C] [HasFiniteLimits C]
      (D : Type u₂) [Category.{v} D]
      (F : C ⥤ D) [F.IsLeftAdjoint] [PreservesFiniteLimits F] :
        (Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms) ∧
        (F.ReflectsIsomorphisms ↔ F.Faithful) ∧
        (Nonempty (ComonadicLeftAdjoint F) ↔ F.Faithful) := by
  have h1 : Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms := by
    constructor
    · rintro ⟨h⟩
      have : (Comonad.comparison (comonadicAdjunction F) ⋙ Comonad.forget _).ReflectsIsomorphisms := inferInstance
      exact reflectsIsomorphisms_of_iso (Comonad.comparisonForget (comonadicAdjunction F))
    · intro h
      have : Comonad.HasEqualizerOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
      have : Comonad.PreservesLimitOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
      exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms (Adjunction.ofIsLeftAdjoint F)⟩
  have h2 : F.ReflectsIsomorphisms ↔ F.Faithful := by
    constructor
    · intro h
      refine ⟨fun {X Y f g} hfg => ?_⟩
      have : IsIso (F.map (equalizer.ι f g)) := by
        have := isLimitForkMapOfIsLimit F _ (equalizerIsEqualizer f g)
        exact isIso_limit_cone_parallelPair_of_eq hfg this
      have := isIso_of_reflects_iso (equalizer.ι f g) F
      exact eq_of_epi_equalizer
    · intro h
      infer_instance
  exact ⟨h1, h2, h1.trans h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_99616.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ D _ F _ _
    exact OMA_Helpers.gen C D F
  · intro C₁ _ J₁ _ C₂ _ J₂ _ F _ _
    exact OMA_Helpers.gen _ _ F
