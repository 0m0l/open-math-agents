import Mathlib

/-! # Representing invariants by spaces
Source: https://mathoverflow.net/questions/420092

The categorical meaning of the classifying-space trick is representability.
A contravariant invariant F on a category C of spaces (or on its homotopy
category) is represented by R when a universal class u in F(R) makes every
class on X a pullback along a unique morphism X ⟶ R. This is the precise
criterion for when the trick works; it makes no claim that arbitrary
invariants are representable.
-/
namespace OMA.S_mo_420092
open CategoryTheory
universe v w

/-- Universal classes, Yoneda representations, and uniqueness of classifying objects. -/
theorem main : ∀ {C : Type w} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v),
    (F.IsRepresentable ↔ ∃ (R : C) (u : F.obj (Opposite.op R)),
      ∀ (X : C) (a : F.obj (Opposite.op X)), ∃! f : X ⟶ R, F.map f.op u = a) ∧
    (∀ (R : C) (u : F.obj (Opposite.op R)),
      (∃ e : yoneda.obj R ≅ F, yonedaEquiv e.hom = u) ↔
      ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u)) ∧
    (∀ (R S : C), (yoneda.obj R ≅ F) → (yoneda.obj S ≅ F) → Nonempty (R ≅ S)) := by sorry
end OMA.S_mo_420092
