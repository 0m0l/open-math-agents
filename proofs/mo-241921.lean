import OMAStatements.S_mo_241921

open OMA.S_mo_241921

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P_mo_241921

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w z

theorem fwd {D : Type u} [Category.{v} D] {C : Type z} [Category.{v} C] (F : D ⥤ C)
    (a : Atom.{v,u,w} D) (h : a.Holds F) (X : Cᵒᵖ) :
    a.Holds (F ⋙ coyoneda.obj X) := by
  cases a with
  | equation f g =>
    simp only [Atom.Holds] at h ⊢
    simp only [Functor.comp_map, h]
  | mono f =>
    simp only [Atom.Holds] at h ⊢
    rw [mono_iff_injective]
    intro x y e
    exact (cancel_mono (F.map f)).1 e
  | iso f =>
    simp only [Atom.Holds] at h ⊢
    exact Functor.map_isIso (coyoneda.obj X) (F.map f)
  | limit K c =>
    simp only [Atom.Holds] at h ⊢
    obtain ⟨hc⟩ := h
    exact ⟨IsLimit.ofIsoLimit (isLimitOfPreserves (coyoneda.obj X) hc)
      (Functor.mapConeMapCone c)⟩
  | factor f s =>
    simp only [Atom.Holds] at h ⊢
    obtain ⟨hm, t, ht⟩ := h
    refine ⟨?_, ?_⟩
    · rw [mono_iff_injective]
      intro x y e
      exact (cancel_mono (F.map s)).1 e
    · refine ⟨TypeCat.ofHom (fun x => x ≫ t), ?_⟩
      ext x
      simp [ht]

theorem bwd {D : Type u} [Category.{v} D] {C : Type z} [Category.{v} C] (F : D ⥤ C)
    (a : Atom.{v,u,w} D) (h : ∀ X : Cᵒᵖ, a.Holds (F ⋙ coyoneda.obj X)) :
    a.Holds F := by
  cases a with
  | equation f g =>
    simp only [Atom.Holds] at h ⊢
    have := types_congr_hom (h (op (F.obj _))) (𝟙 _)
    simpa using this
  | mono f =>
    simp only [Atom.Holds] at h ⊢
    constructor
    intro Z x y e
    have := (mono_iff_injective _).1 (h (op Z))
    exact this e
  | iso f =>
    simp only [Atom.Holds] at h ⊢
    rw [isIso_iff_yoneda_map_bijective]
    intro T
    exact (isIso_iff_bijective _).1 (h (op T))
  | limit K c =>
    simp only [Atom.Holds] at h ⊢
    refine ⟨coyonedaJointlyReflectsLimits _ _ (fun X => ?_)⟩
    exact IsLimit.ofIsoLimit (h X).some (Functor.mapConeMapCone c).symm
  | factor f s =>
    simp only [Atom.Holds] at h ⊢
    refine ⟨?_, ?_⟩
    · constructor
      intro Z x y e
      exact (mono_iff_injective _).1 (h (op Z)).1 e
    · obtain ⟨_, t, ht⟩ := h (op (F.obj _))
      refine ⟨t (𝟙 _), ?_⟩
      have := types_congr_hom ht (𝟙 _)
      simpa using this

end OMA.P_mo_241921

theorem OMA.solution : type_of% @OMA.S_mo_241921.main := by
  intro D _ P Q h C _ F hP a ha
  apply OMA.P_mo_241921.bwd
  intro X
  exact h (F ⋙ coyoneda.obj X) (fun b hb => OMA.P_mo_241921.fwd F b (hP b hb) X) a ha
