import Mathlib

/-!
# Right inverses of surjections and existence of skeletons of categories

Source: https://mathoverflow.net/questions/220984

The question discusses the relationship between the Axiom of Choice for Conglomerates
(every surjective map has a right inverse) and the existence of skeletons for categories.
For any category `C`, the existence of a skeleton (a full skeletal subcategory containing a
representative of every isomorphism class) is constructively equivalent to the existence of a
right inverse for the canonical surjection from objects of `C` to isomorphism classes of `C`,
and any two skeletons of `C` are canonically in bijection.
-/

namespace OMA.S_mo_220984

open CategoryTheory

/-- The isomorphism equivalence relation on objects of a category `C`. -/
def isoSetoid (C : Type*) [Category C] : Setoid C where
  r X Y := Nonempty (X ≅ Y)
  iseqv :=
    ⟨fun X => ⟨Iso.refl X⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- A subset `S` of objects of `C` forms a skeleton of `C` if it contains a unique
representative from each isomorphism class. -/
def IsSkeletonSet {C : Type*} [Category C] (S : Set C) : Prop :=
  (∀ X ∈ S, ∀ Y ∈ S, Nonempty (X ≅ Y) → X = Y) ∧
    (∀ X : C, ∃ Y ∈ S, Nonempty (X ≅ Y))

/-- For every category `C`:
1. The existence of a skeleton set `S ⊆ C` is equivalent to the existence of a right inverse
   to the canonical surjection `Quotient.mk (isoSetoid C) : C → Quotient (isoSetoid C)`.
2. Any two skeleton sets `S₁, S₂` of `C` are in bijection via isomorphism. -/
theorem main :
    ∀ (C : Type) [Category C],
      ((∃ S : Set C, IsSkeletonSet S) ↔
        ∃ s : Quotient (isoSetoid C) → C,
          ∀ q : Quotient (isoSetoid C), Quotient.mk (isoSetoid C) (s q) = q) ∧
      (∀ S₁ S₂ : Set C, IsSkeletonSet S₁ → IsSkeletonSet S₂ →
        ∃ e : S₁ ≃ S₂, ∀ x : S₁, Nonempty ((x : C) ≅ (e x : C))) := by
  sorry

end OMA.S_mo_220984
