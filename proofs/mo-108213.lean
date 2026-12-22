import OMAStatements.S_mo_108213

/-
The multiplicative system in a symmetric monoidal category (MathOverflow 108213).
Source: Zhaoting Wei, https://mathoverflow.net/questions/108213
Statement and first proof: @AndrewG179, lefttosolve2/open-math-agents#170805.
Earlier shortening: @hamehrabi, #230623 (also #198722).
Modified by @science-prince: replace the inductive closure by functor tests.
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
-/

open CategoryTheory MonoidalCategory Functor.Monoidal OMA.S_mo_108213
universe u v

-- Test against exactly the functors in the desired universal property.
private def tested {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (S : System C) : MorphismProperty C := fun _ _ f =>
  ∀ (D : Type u) [Category.{max u v} D] [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Monoidal], S.arrows.IsInvertedBy F →
      (∀ X : S.objects, Inv (F.obj X.val)) → IsIso (F.map f)

theorem OMA.solution : type_of% @OMA.S_mo_108213.main := by
  intro C c m s S
  let W := tested S
  have : W.IsMonoidal := {
    id_mem := by
      intro A D d n t F _ _ _
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    comp_mem := by
      intro A B E f g hf hg D d n t F _ a b
      have ih := hf D F a b
      have := hg D F a b
      rw [Functor.map_comp]
      infer_instance
    whiskerLeft := by
      intro A B E g hg D d n t F _ a b
      have := hg D F a b
      rw [map_whiskerLeft]
      infer_instance
    whiskerRight := by
      intro A B f hf E D d n t F _ a b
      have := hf D F a b
      rw [map_whiskerRight]
      infer_instance }
  have arr : S.arrows ≤ W := fun _ _ f h _ _ _ _ _ _ a _ => a f h
  have cmp : ∀ X, W (S.compare X) := by
    intro X D d n t F _ a b
    have h := a _ (S.compatible X)
    rw [map_whiskerLeft, isIso_comp_left_iff, isIso_comp_right_iff] at h
    obtain ⟨B, _, ⟨e⟩⟩ := b X
    -- Tensor once more on the left. The composite is naturally the identity.
    apply (NatIso.isIso_map_iff ((tensorLeftTensor B (F.obj X.val)).symm ≪≫
      (tensoringLeft D).mapIso e ≪≫ leftUnitorNatIso D) _).mp
    change IsIso (B ◁ F.obj X.val ◁ F.map (S.compare X))
    infer_instance
  have units (D : Type _) [Category.{_} D] [MonoidalCategory D] [SymmetricCategory D]
      (F : C ⥤ D) [F.Monoidal] (h : W.IsInvertedBy F) (X : S.objects) : Inv (F.obj X.val) := by
    have := h _ (cmp X)
    let e := μIso F X.val (S.partner X) ≪≫ asIso (F.map (S.compare X)) ≪≫ (εIso F).symm
    exact ⟨_, ⟨e⟩, ⟨(β_ _ _) ≪≫ e⟩⟩
  refine ⟨W, inferInstance, arr, cmp, ?_, ?_⟩
  · intro D d n t F _
    exact ⟨fun h => ⟨fun _ _ f hf => h f (arr _ hf), units D F h⟩,
      fun h _ _ _ hf => hf D F h.1 h.2⟩
  · let L := Localization.Monoidal.toMonoidalCategory W.Q W (Iso.refl _)
    exact ⟨_, inferInstance, inferInstance, L, inferInstance, ⟨inferInstance⟩,
      units _ L (Localization.inverts L W)⟩
