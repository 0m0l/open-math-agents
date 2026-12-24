import OMAStatements.S_mo_99616
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ v v₁ v₂ w

namespace MO99616

private lemma comonad_forget_reflectsIsomorphisms {C : Type u₁} [Category.{v} C]
    (G : Comonad C) : G.forget.ReflectsIsomorphisms := by
  constructor
  intro X Y f hf
  haveI : IsIso f.f := hf
  have hcomm : Y.a ≫ G.map (inv f.f) = inv f.f ≫ X.a := by
    have h1 := f.h
    calc Y.a ≫ G.map (inv f.f)
        = (inv f.f ≫ f.f) ≫ Y.a ≫ G.map (inv f.f) := by rw [IsIso.inv_hom_id, Category.id_comp]
      _ = inv f.f ≫ (f.f ≫ Y.a) ≫ G.map (inv f.f) := by simp only [Category.assoc]
      _ = inv f.f ≫ (X.a ≫ G.map f.f) ≫ G.map (inv f.f) := by rw [h1]
      _ = inv f.f ≫ X.a ≫ (G.map f.f ≫ G.map (inv f.f)) := by rw [Category.assoc]
      _ = inv f.f ≫ X.a := by
          rw [← G.map_comp, IsIso.hom_inv_id, G.map_id, Category.comp_id]
  exact ⟨⟨{ f := inv f.f, h := hcomm }, by ext; simp, by ext; simp⟩⟩

private lemma reflectsIsomorphisms_of_comonadic {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) (hc : ComonadicLeftAdjoint F) :
    F.ReflectsIsomorphisms := by
  haveI : ComonadicLeftAdjoint F := hc
  let adj := comonadicAdjunction F
  haveI : (Comonad.comparison adj).ReflectsIsomorphisms := inferInstance
  haveI : adj.toComonad.forget.ReflectsIsomorphisms := comonad_forget_reflectsIsomorphisms _
  haveI : (Comonad.comparison adj ⋙ adj.toComonad.forget).ReflectsIsomorphisms := inferInstance
  let e : Comonad.comparison adj ⋙ adj.toComonad.forget ≅ F := Comonad.comparisonForget adj
  constructor
  intro X Y f hf
  haveI : IsIso (F.map f) := hf
  have hnat : (Comonad.comparison adj ⋙ adj.toComonad.forget).map f =
      e.hom.app X ≫ F.map f ≫ e.inv.app Y := by
    calc (Comonad.comparison adj ⋙ adj.toComonad.forget).map f
        = (Comonad.comparison adj ⋙ adj.toComonad.forget).map f ≫ (e.hom.app Y ≫ e.inv.app Y) := by
          rw [Iso.hom_inv_id_app, Category.comp_id]
      _ = ((Comonad.comparison adj ⋙ adj.toComonad.forget).map f ≫ e.hom.app Y) ≫ e.inv.app Y := by
          rw [Category.assoc]
      _ = (e.hom.app X ≫ F.map f) ≫ e.inv.app Y := by rw [e.hom.naturality]
      _ = e.hom.app X ≫ F.map f ≫ e.inv.app Y := by rw [Category.assoc]
  haveI : IsIso ((Comonad.comparison adj ⋙ adj.toComonad.forget).map f) := by
    rw [hnat]; infer_instance
  exact isIso_of_reflects_iso f (Comonad.comparison adj ⋙ adj.toComonad.forget)

private lemma equiv_for_balanced {C : Type u₁} [Category.{v} C] [Balanced C]
    [HasFiniteLimits C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) [F.IsLeftAdjoint] [PreservesFiniteLimits F] :
    (Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms) ∧
    (F.ReflectsIsomorphisms ↔ F.Faithful) ∧
    (Nonempty (ComonadicLeftAdjoint F) ↔ F.Faithful) := by
  have h12 : Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms := by
    constructor
    · rintro ⟨hc⟩
      exact reflectsIsomorphisms_of_comonadic F hc
    · intro hrefl
      haveI : F.ReflectsIsomorphisms := hrefl
      haveI : Comonad.HasEqualizerOfIsCosplitPair F := ⟨fun _ _ => inferInstance⟩
      haveI : Comonad.PreservesLimitOfIsCosplitPair F := ⟨fun _ _ _ => inferInstance⟩
      exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
        (Adjunction.ofIsLeftAdjoint F)⟩
  have h23 : F.ReflectsIsomorphisms ↔ F.Faithful := by
    constructor
    · intro hrefl
      haveI : F.ReflectsIsomorphisms := hrefl
      refine ⟨fun {X Y} u v huv => ?_⟩
      have hfork : IsLimit (Fork.ofι (F.map (equalizer.ι u v))
          (by rw [← F.map_comp, ← F.map_comp, equalizer.condition]) : Fork (F.map u) (F.map v)) :=
        isLimitForkMapOfIsLimit F (equalizer.condition u v) (equalizerIsEqualizer u v)
      have hlift : ∃ s : F.obj X ⟶ F.obj (equalizer u v),
          s ≫ F.map (equalizer.ι u v) = 𝟙 (F.obj X) := by
        refine ⟨Fork.IsLimit.lift hfork (𝟙 (F.obj X)) (by rw [Category.id_comp, Category.id_comp, huv]), ?_⟩
        exact Fork.IsLimit.lift_ι hfork
      obtain ⟨s, hs⟩ := hlift
      haveI : Mono (F.map (equalizer.ι u v)) := inferInstance
      have hsec : F.map (equalizer.ι u v) ≫ s = 𝟙 (F.obj (equalizer u v)) := by
        apply (cancel_mono (F.map (equalizer.ι u v))).mp
        rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
      haveI : IsIso (F.map (equalizer.ι u v)) := ⟨⟨s, hsec, hs⟩⟩
      haveI : IsIso (equalizer.ι u v) := isIso_of_reflects_iso (equalizer.ι u v) F
      apply (cancel_epi (equalizer.ι u v)).mp
      exact equalizer.condition u v
    · intro hfaith
      haveI : F.Faithful := hfaith
      refine ⟨fun {X Y} f hf => ?_⟩
      haveI : IsIso (F.map f) := hf
      haveI : Mono f := Functor.mono_of_mono_map F inferInstance
      haveI : Epi f := Functor.epi_of_epi_map F inferInstance
      exact isIso_of_mono_of_epi f
  exact ⟨h12, h23, h12.trans h23⟩

end MO99616

theorem OMA.solution : type_of% @OMA.S_mo_99616.main := by
  refine ⟨fun C _ _ _ D _ F _ _ => MO99616.equiv_for_balanced F, ?_⟩
  intro C₁ _ J₁ _ C₂ _ J₂ _ fStar _ _
  exact MO99616.equiv_for_balanced fStar
