import OMAStatements.S_mo_486734
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

open OMA.S_mo_486734
open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_486734.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y X' Y' f g h k
    simp only [tensorator, Category.assoc, tensorHom_comp_tensorHom]
  · intro X Y Z f g h
    let U := 𝟙_ C
    let δ : U ⟶ U ⊗ U := (λ_ U).inv
    change (δ ≫ ((δ ≫ (f ⊗ₘ g)) ⊗ₘ h)) ≫ (α_ X Y Z).hom =
      δ ≫ (f ⊗ₘ (δ ≫ (g ⊗ₘ h)))
    have hleft : (δ ≫ (f ⊗ₘ g)) ⊗ₘ h =
        (δ ⊗ₘ 𝟙 U) ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have hright : f ⊗ₘ (δ ≫ (g ⊗ₘ h)) =
        (𝟙 U ⊗ₘ δ) ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    simp only [hleft, hright, Category.assoc, associator_naturality,
      tensorHom_id, id_tensorHom]
    rw [← leftUnitor_tensor_inv_assoc U U, leftUnitor_inv_naturality_assoc δ]
  · intro X f
    simp only [tensorator, Category.assoc, id_tensorHom, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  · intro X f
    simp only [tensorator, Category.assoc, tensorHom_id, rightUnitor_naturality,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
