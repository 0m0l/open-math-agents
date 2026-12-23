import OMAStatements.S_mo_486734
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

open CategoryTheory MonoidalCategory OMA.S_mo_486734

theorem OMA.solution : type_of% @OMA.S_mo_486734.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y X' Y' f g h k
    simp [tensorator, Category.assoc]
  · intro X Y Z f g h
    dsimp only [tensorator]
    have hsplit1 : ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) ⊗ₘ h =
        ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have hsplit2 : f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h)) =
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [hsplit1, hsplit2, Category.assoc, Category.assoc, associator_naturality,
      ← Category.assoc, ← Category.assoc]
    have hcoh : ((λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C))) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
        (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) := by
      rw [← cancel_mono (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← cancel_mono ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C))]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.id_comp, tensorHom_id, id_whiskerRight,
        Category.comp_id]
      have h1 : (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
            ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
        rw [← cancel_epi (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).hom)]
        simp only [← Category.assoc]
        rw [tensorHom_comp_tensorHom, Category.id_comp, Iso.hom_inv_id, tensorHom_id, id_whiskerRight,
          Category.id_comp, Category.comp_id]
        have htri := triangle (𝟙_ C) (𝟙_ C)
        rw [← unitors_equal] at htri
        rw [← cancel_epi (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom]
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        simpa [tensorHom_id, id_tensorHom] using htri.symm
      rw [h1, Category.comp_id]
    rw [hcoh, Category.assoc]
  · intro X f
    dsimp only [tensorator]
    rw [Category.assoc, id_tensorHom, leftUnitor_naturality, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  · intro X f
    dsimp only [tensorator]
    rw [Category.assoc, tensorHom_id, rightUnitor_naturality, ← Category.assoc,
      ← unitors_equal, Iso.inv_hom_id, Category.id_comp]
