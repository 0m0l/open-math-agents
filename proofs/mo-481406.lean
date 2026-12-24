import OMAStatements.S_mo_481406
import Mathlib

open CategoryTheory Limits Opposite TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_481406.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ X Y Z f g
    exact ⟨rfl, rfl, fun F W => rfl⟩
  · intro A _ _ X Y Z _ _ _ f g _ _ _ _
    exact ⟨rfl, rfl⟩
  · intro C₁ _ C₂ _ L R adj _ I _
    refine ⟨Injective.injective_of_adjoint adj I, ?_⟩
    intro _ _ _ K hK n
    haveI := hK n
    exact Injective.injective_of_adjoint adj (K.X n)
  · intro C₁ _ L adj
    exact ⟨adj.leftAdjointUniq Adjunction.id⟩
  · intro C₁ _ C₂ _ C₃ _ C₄ _ L₁ R₁ adj₁ L₂ R₂ adj₂ L₃ R₃ adj₃ L₁₂ adj₁₂ L₂₃ adj₂₃ L₁₂₃ adj₁₂₃
    let e₁₂ : L₁ ⋙ L₂ ≅ L₁₂ := (adj₁.comp adj₂).leftAdjointUniq adj₁₂
    let e₂₃ : L₂ ⋙ L₃ ≅ L₂₃ := (adj₂.comp adj₃).leftAdjointUniq adj₂₃
    let e₁' : L₁ ⋙ L₂₃ ≅ L₁₂₃ := Adjunction.leftAdjointUniq (G := R₃ ⋙ R₂ ⋙ R₁) (adj₁.comp adj₂₃) adj₁₂₃
    refine ⟨e₁₂, e₂₃, e₁', Functor.isoWhiskerRight e₁₂.symm L₃ ≪≫ Functor.associator L₁ L₂ L₃ ≪≫
      Functor.isoWhiskerLeft L₁ e₂₃ ≪≫ e₁', ?_, ?_, ?_⟩
    · ext X
      simp [← Functor.map_comp_assoc]
    · intro X
      exact Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂) adj₁₂ X
    · intro X
      exact Adjunction.unit_leftAdjointUniq_hom_app (G := R₃ ⋙ R₂ ⋙ R₁) (adj₁.comp adj₂₃) adj₁₂₃ X
