import OMAStatements.S_mo_271013
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_271013.main := by
  intro C _ _ A M D μ η ρ ev coev hη hμ h1 h2
  letI : ExactPairing M D :=
    { coevaluation' := coev
      evaluation' := ev
      coevaluation_evaluation' := by
        rw [← cancel_epi (ρ_ D).inv, ← cancel_mono (λ_ D).hom]
        simpa using h1
      evaluation_coevaluation' := by
        rw [← cancel_epi (λ_ M).inv, ← cancel_mono (ρ_ M).hom]
        simpa using h2 }
  have key : ∀ (X : C) (f : X ⟶ D),
      (tensorRightHomEquiv X M D (𝟙_ C)).symm (f ≫ (λ_ D).inv) = f ▷ M ≫ ev := by
    intro X f
    have h : (ε_ M D) = ev := rfl
    simp [tensorRightHomEquiv, h, ← unitors_equal]
  have inj : ∀ (X : C) (f g : X ⟶ D), f ▷ M ≫ ev = g ▷ M ≫ ev → f = g := by
    intro X f g h
    rw [← key, ← key] at h
    exact (cancel_mono _).1 ((tensorRightHomEquiv X M D (𝟙_ C)).symm.injective h)
  obtain ⟨act, hact⟩ : ∃ act : D ⊗ A ⟶ D,
      act ▷ M ≫ ev = (α_ D A M).hom ≫ D ◁ ρ ≫ ev := by
    refine ⟨tensorRightHomEquiv (D ⊗ A) M D (𝟙_ C)
      ((α_ D A M).hom ≫ D ◁ ρ ≫ ev) ≫ (λ_ D).hom, ?_⟩
    rw [← key]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  refine ⟨act, inj _ _ _ ?_, inj _ _ _ ?_⟩
  · rw [comp_whiskerRight, Category.assoc, hact, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, hη, triangle_assoc]
  · have e : (act ▷ A) ▷ M ≫ (α_ D A M).hom ≫ D ◁ ρ ≫ ev =
        (α_ (D ⊗ A) A M).hom ≫ (D ⊗ A) ◁ ρ ≫ act ▷ M ≫ ev := by
      rw [associator_naturality_left_assoc, whisker_exchange_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hact, e, hact, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, hμ]
    simp
