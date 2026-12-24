import OMAStatements.S_mo_481406
import Mathlib

open CategoryTheory Limits Opposite TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_481406.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ X Y Z f g
    refine ⟨?_, ?_, fun _ _ => rfl⟩
    · apply CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)
    · apply CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)
  · intro A _ _ X Y Z _ _ _ f g _ _ _ _
    refine ⟨?_, ?_⟩
    · apply CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext n; simp; rfl)
    · apply CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by ext n; simp; rfl)
  · intro C₁ _ C₂ _ L R adj _ I _
    haveI : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
    refine ⟨inferInstance, fun K hK n => ?_⟩
    haveI : Injective (K.X n) := hK n
    change Injective (R.obj (K.X n))
    infer_instance
  · intro C₁ _ L_id adj
    exact ⟨adj.leftAdjointUniq Adjunction.id⟩
  · intro C₁ _ C₂ _ C₃ _ C₄ _ L₁ R₁ adj₁ L₂ R₂ adj₂ L₃ R₃ adj₃ L₁₂ adj₁₂ L₂₃ adj₂₃ L₁₂₃ adj₁₂₃
    let e₁₂ : L₁ ⋙ L₂ ≅ L₁₂ := (adj₁.comp adj₂).leftAdjointUniq adj₁₂
    let e₂₃ : L₂ ⋙ L₃ ≅ L₂₃ := (adj₂.comp adj₃).leftAdjointUniq adj₂₃
    let e₁_₂₃ : L₁ ⋙ L₂₃ ≅ L₁₂₃ := (adj₁.comp adj₂₃).leftAdjointUniq adj₁₂₃
    let e₁₂_₃ : L₁₂ ⋙ L₃ ≅ L₁₂₃ := (adj₁₂.comp adj₃).leftAdjointUniq adj₁₂₃
    refine ⟨e₁₂, e₂₃, e₁_₂₃, e₁₂_₃, ?_,
      fun X => Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂) adj₁₂ X,
      fun X => Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂₃) adj₁₂₃ X⟩
    ext X
    apply (((adj₁.comp adj₂).comp adj₃).homEquiv X (L₁₂₃.obj X)).injective
    have hL : (((adj₁.comp adj₂).comp adj₃).homEquiv X (L₁₂₃.obj X))
        (((Functor.associator L₁ L₂ L₃).hom.app X) ≫
          e₂₃.hom.app (L₁.obj X) ≫ e₁_₂₃.hom.app X) = adj₁₂₃.unit.app X := by
      rw [Adjunction.homEquiv_unit]
      have hu : ((adj₁.comp adj₂).comp adj₃).unit.app X =
          adj₁.unit.app X ≫ R₁.map ((adj₂.comp adj₃).unit.app (L₁.obj X)) := by
        simp [Adjunction.comp_unit_app, Category.assoc]
      rw [hu, show ((Functor.associator L₁ L₂ L₃).hom.app X) = 𝟙 _ from rfl, Category.id_comp,
        Functor.map_comp, Category.assoc]
      change adj₁.unit.app X ≫ R₁.map ((adj₂.comp adj₃).unit.app (L₁.obj X)) ≫
        R₁.map ((R₃ ⋙ R₂).map (e₂₃.hom.app (L₁.obj X))) ≫
        (R₃ ⋙ R₂ ⋙ R₁).map (e₁_₂₃.hom.app X) = adj₁₂₃.unit.app X
      rw [← Category.assoc (R₁.map _), ← R₁.map_comp]
      have he23 := Adjunction.unit_leftAdjointUniq_hom_app (adj₂.comp adj₃) adj₂₃ (L₁.obj X)
      rw [show (adj₂.comp adj₃).unit.app (L₁.obj X) ≫
          (R₃ ⋙ R₂).map (e₂₃.hom.app (L₁.obj X)) = adj₂₃.unit.app (L₁.obj X) from he23]
      rw [← Category.assoc]
      rw [← Adjunction.comp_unit_app adj₁ adj₂₃ X]
      exact Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂₃) adj₁₂₃ X
    have hR : (((adj₁.comp adj₂).comp adj₃).homEquiv X (L₁₂₃.obj X))
        (L₃.map (e₁₂.hom.app X) ≫ e₁₂_₃.hom.app X) = adj₁₂₃.unit.app X := by
      rw [Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
      simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
      have hnat : (R₂ ⋙ R₁).map (adj₃.unit.app ((L₁ ⋙ L₂).obj X)) ≫
          (R₂ ⋙ R₁).map (R₃.map (L₃.map (e₁₂.hom.app X))) =
          (R₂ ⋙ R₁).map (e₁₂.hom.app X) ≫ (R₂ ⋙ R₁).map (adj₃.unit.app (L₁₂.obj X)) := by
        rw [← (R₂ ⋙ R₁).map_comp, ← (R₂ ⋙ R₁).map_comp]
        exact congrArg (R₂ ⋙ R₁).map (adj₃.unit.naturality (e₁₂.hom.app X)).symm
      simp only [Functor.comp_map] at hnat
      rw [← Category.assoc (R₁.map (R₂.map (adj₃.unit.app _))), hnat, Category.assoc]
      rw [← Category.assoc ((adj₁.comp adj₂).unit.app X)]
      rw [show (adj₁.comp adj₂).unit.app X ≫ R₁.map (R₂.map (e₁₂.hom.app X)) =
          adj₁₂.unit.app X from Adjunction.unit_leftAdjointUniq_hom_app (adj₁.comp adj₂) adj₁₂ X]
      rw [← Category.assoc]
      rw [show adj₁₂.unit.app X ≫ R₁.map (R₂.map (adj₃.unit.app (L₁₂.obj X))) =
          (adj₁₂.comp adj₃).unit.app X from (Adjunction.comp_unit_app adj₁₂ adj₃ X).symm]
      exact Adjunction.unit_leftAdjointUniq_hom_app (adj₁₂.comp adj₃) adj₁₂₃ X
    exact hL.trans hR.symm
