import OMAStatements.S_mo_436400
import Mathlib

namespace OMA.MO436400

open OMA.S_mo_436400

open OMA.S_mo_436400

open CategoryTheory
theorem main' : 
    ∀ (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) (x : D) (P : C),
    Function.Surjective (frame : Lift F x P → (F.obj P ⟶ x)) ∧
    ∀ a b : Lift F x P, frame a = frame b ↔ ∃! f : a.right.left ⟶ b.right.left,
       a.hom ≫ f = b.hom ∧ F.map f ≫ b.right.hom = a.right.hom
    := by
  intro C D _ _ F x P
  have key : ∀ (X Y : C) (p : P ⟶ X) (q : P ⟶ Y) (α : F.obj X ⟶ x) (β : F.obj Y ⟶ x), (F.map p ≫ α = F.map q ≫ β ↔ ∃! f : X ⟶ Y, p ≫ f = q ∧ F.map f ≫ β = α) := by
    intro X Y p q α β
    constructor
    · intro h
      refine ⟨CategoryTheory.inv p ≫ q, ⟨?_, ?_⟩, ?_⟩
      · rw [IsIso.hom_inv_id_assoc]
      · rw [F.map_comp, Category.assoc, ← h, ← F.map_comp_assoc, IsIso.inv_hom_id, F.map_id, Category.id_comp]
      · rintro f ⟨h1, -⟩
        exact (IsIso.eq_inv_comp p).mpr h1
    · rintro ⟨f, ⟨h1, h2⟩, -⟩
      rw [← h2, ← F.map_comp_assoc, h1]
  refine ⟨?_, ?_⟩
  · intro g
    refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk g) (𝟙 P), ?_⟩
    show F.map (𝟙 P) ≫ g = g
    rw [F.map_id, Category.id_comp]
  · intro a b
    exact key a.right.left b.right.left a.hom b.hom a.right.hom b.right.hom

end OMA.MO436400

theorem OMA.solution : type_of% @OMA.S_mo_436400.main := by
  exact OMA.MO436400.main'
