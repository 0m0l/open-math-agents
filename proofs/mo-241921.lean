import OMAStatements.S_mo_241921
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_241921
open OMA.S_mo_241921
universe v₁ u₁ w₁ z₁

lemma pres {D : Type u₁} [Category.{v₁} D] {C : Type z₁} [Category.{v₁} C] (F : D ⥤ C) (c : Cᵒᵖ)
    (a : Atom.{v₁,u₁,w₁} D) (h : a.Holds F) : a.Holds (F ⋙ coyoneda.obj c) := by
  cases a with
  | equation f g =>
    change (coyoneda.obj c).map (F.map f) = (coyoneda.obj c).map (F.map g)
    have h' : F.map f = F.map g := h
    rw [h']
  | mono f =>
    have h' : Mono (F.map f) := h
    change Mono ((coyoneda.obj c).map (F.map f))
    rw [mono_iff_injective]
    intro x y hxy
    exact (cancel_mono (F.map f)).mp hxy
  | iso f =>
    have h' : IsIso (F.map f) := h
    change IsIso ((coyoneda.obj c).map (F.map f))
    infer_instance
  | limit K c0 =>
    obtain ⟨hl⟩ := h
    exact ⟨isLimitOfPreserves (coyoneda.obj c) hl⟩
  | factor f s =>
    obtain ⟨hm, t, ht⟩ := h
    refine ⟨?_, (coyoneda.obj c).map t, ?_⟩
    · change Mono ((coyoneda.obj c).map (F.map s))
      rw [mono_iff_injective]
      intro x y hxy
      exact (cancel_mono (F.map s)).mp hxy
    · change (coyoneda.obj c).map t ≫ (coyoneda.obj c).map (F.map s) = (coyoneda.obj c).map (F.map f)
      rw [← Functor.map_comp, ht]

lemma refl {D : Type u₁} [Category.{v₁} D] {C : Type z₁} [Category.{v₁} C] (F : D ⥤ C)
    (a : Atom.{v₁,u₁,w₁} D) (h : ∀ c : Cᵒᵖ, a.Holds (F ⋙ coyoneda.obj c)) : a.Holds F := by
  cases a with
  | @equation A B f g =>
    have h0 : (F ⋙ coyoneda.obj (op (F.obj A))).map f = (F ⋙ coyoneda.obj (op (F.obj A))).map g :=
      h (op (F.obj A))
    have h' := types_congr_hom h0 (𝟙 _)
    change 𝟙 _ ≫ F.map f = 𝟙 _ ≫ F.map g at h'
    change F.map f = F.map g
    simpa using h'
  | mono f =>
    constructor
    intro Z g k hgk
    have h' : Mono ((coyoneda.obj (op Z)).map (F.map f)) := h (op Z)
    rw [mono_iff_injective] at h'
    exact h' hgk
  | iso f =>
    apply isIso_of_yoneda_map_bijective
    intro T
    have h' : IsIso ((coyoneda.obj (op T)).map (F.map f)) := h (op T)
    rw [isIso_iff_bijective] at h'
    exact h'
  | limit K c0 =>
    exact ⟨coyonedaJointlyReflectsLimits (K ⋙ F) (F.mapCone c0) (fun c => (h c).some)⟩
  | @factor A S B f s =>
    have hm : Mono (F.map s) := by
      constructor
      intro Z g k hgk
      have h' : Mono ((coyoneda.obj (op Z)).map (F.map s)) := (h (op Z)).1
      rw [mono_iff_injective] at h'
      exact h' hgk
    refine ⟨hm, ?_⟩
    obtain ⟨-, t, ht⟩ := h (op (F.obj A))
    refine ⟨t (𝟙 _), ?_⟩
    have := types_congr_hom ht (𝟙 _)
    change t (𝟙 _) ≫ F.map s = 𝟙 _ ≫ F.map f at this
    simpa using this

end OMA.P_mo_241921

theorem OMA.solution : type_of% @OMA.S_mo_241921.main := by
  intro D _ premises conclusions H C _ F hP a ha
  apply OMA.P_mo_241921.refl F a
  intro c
  exact H (F ⋙ coyoneda.obj c) (fun b hb => OMA.P_mo_241921.pres F c b (hP b hb)) a ha
