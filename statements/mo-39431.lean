import Mathlib

open CategoryTheory

namespace OMA.S_mo_39431

/-- The congruence relation on morphisms of an abelian category identifying morphisms whose
difference factors through a bijective (simultaneously projective and injective) object. -/
def bijectiveRel (E : Type 1) [Category.{0, 1} E] [Abelian E] : HomRel E :=
  fun X Y f g => ∃ (P : E), Projective P ∧ Injective P ∧
    ∃ (α : X ⟶ P) (β : P ⟶ Y), f - g = α ≫ β

/-- The cube category `Δ₁ × Δ₁ × Δ₁` realized as the product preorder `Fin 2 × Fin 2 × Fin 2`. -/
abbrev Cube : Type := Fin 2 × Fin 2 × Fin 2

/-- For every abelian Frobenius category `E` (an abelian category with enough projectives and
injectives in which projectives coincide with injectives), is the pointwise residue class functor
from cube diagrams in `E` to cube diagrams in the stable category `E / bijective` dense, i.e.,
surjective on isomorphism classes? -/
theorem main :
    ∀ (E : Type 1) [Category.{0, 1} E] [Abelian E] [EnoughProjectives E] [EnoughInjectives E],
      (∀ P : E, Projective P ↔ Injective P) →
      ∀ (G : Cube ⥤ CategoryTheory.Quotient (bijectiveRel E)),
        ∃ (F : Cube ⥤ E),
          Nonempty (F ⋙ CategoryTheory.Quotient.functor (bijectiveRel E) ≅ G) := by
  sorry

end OMA.S_mo_39431
