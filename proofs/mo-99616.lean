import OMAStatements.S_mo_99616
import Mathlib

namespace OMA_H_S

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v

theorem key (C : Type u₁) [Category.{v} C] [Balanced C] [HasFiniteLimits C]
    (D : Type u₂) [Category.{v} D]
    (F : C ⥤ D) [F.IsLeftAdjoint] [PreservesFiniteLimits F] :
    (Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms) ∧
    (F.ReflectsIsomorphisms ↔ F.Faithful) ∧
    (Nonempty (ComonadicLeftAdjoint F) ↔ F.Faithful) := by
  have h1 : Nonempty (ComonadicLeftAdjoint F) → F.ReflectsIsomorphisms := by
    rintro ⟨h⟩
    have : (Comonad.comparison h.adj).IsEquivalence := h.eqv
    exact reflectsIsomorphisms_of_iso (Comonad.comparisonForget h.adj)
  have h2 : F.ReflectsIsomorphisms → Nonempty (ComonadicLeftAdjoint F) := by
    intro h
    have : Comonad.HasEqualizerOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
    have : Comonad.PreservesLimitOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
    exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
      (Adjunction.ofIsLeftAdjoint F)⟩
  have h3 : F.ReflectsIsomorphisms → F.Faithful := by
    intro h
    constructor
    intro X Y f g hfg
    have : IsIso (F.map (equalizer.ι f g)) := by
      exact isIso_limit_cone_parallelPair_of_eq hfg
        (isLimitForkMapOfIsLimit F (equalizer.condition f g) (equalizerIsEqualizer f g))
    have : IsIso (equalizer.ι f g) := isIso_of_reflects_iso _ F
    exact eq_of_epi_equalizer
  have h4 : F.Faithful → F.ReflectsIsomorphisms := by
    intro h
    exact reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms F
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨fun h => h3 (h1 h), fun h => h2 (h4 h)⟩⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_99616.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ D _ F _ _
    exact OMA_H_S.key C D F
  · intro C₁ _ J₁ _ C₂ _ J₂ _ fStar _ _
    exact OMA_H_S.key _ _ fStar
