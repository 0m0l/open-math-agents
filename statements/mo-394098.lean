import Mathlib

/-!
# What is a cotopos?

Source: https://mathoverflow.net/questions/394098

The particular question asks when cobase change along a morphism `f : X ⟶ Y`
has both adjoints. The known adjunction in the post has its order reversed:
pushout `X/C ⥤ Y/C` is left adjoint to precomposition `Y/C ⥤ X/C`.
In a category with pushouts, every pushout functor has a left adjoint as well
if and only if every coslice is cocartesian coclosed. Equivalently, every slice
of the opposite category is cartesian closed.

The author's follow-up confirms the local closure interpretation.

For the general question, an elementary cotopos is a category whose opposite
is an elementary topos. Every coslice of an elementary cotopos is an
elementary cotopos. Slices need not be: the slice of the opposite of the
category of types over the singleton has the opposite of the category of
pointed types as its category. Finally, the category of types is itself
not an elementary cotopos. This gives the counterexample of ordinary
set-valued cosheaves on a one-point space to a general cosheaf analogy.
-/

namespace OMA.S_mo_394098

open CategoryTheory CategoryTheory.Limits

universe v u

/-- Each slice has exponentials, expressed by adjoints to products with a fixed object. -/
def LocallyCartesianClosed (C : Type u) [Category.{v} C] [HasPullbacks C] : Prop :=
  letI (X : C) : HasBinaryProducts (Over X) := Over.ConstructProducts.over_binaryProduct_of_pullback
  ∀ (X : C) (A : Over X), (prod.functor.obj A).IsLeftAdjoint

/-- The dual of an elementary topos, using the locally cartesian closed characterization. -/
def ElementaryCotopos (C : Type u) [Category.{v} C] : Prop :=
  ∃ h : HasFiniteLimits Cᵒᵖ, letI := h
    LocallyCartesianClosed Cᵒᵖ ∧ HasSubobjectClassifier Cᵒᵖ

/-- The criterion for an adjoint triple, closure of cotopoi under coslices,
and counterexamples for slices and for ordinary set-valued cosheaves. -/
theorem main :
    (∀ (C : Type u) [Category.{v} C] [HasPushouts C],
      LocallyCartesianClosed Cᵒᵖ ↔
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ L : Under Y ⥤ Under X,
          Nonempty (L ⊣ Under.pushout f) ∧ Nonempty (Under.pushout f ⊣ Under.map f)) ∧
    (∀ (C : Type u) [Category.{v} C], ElementaryCotopos C →
      ∀ B : C, ElementaryCotopos (Under B)) ∧
    (ElementaryCotopos (Type)ᵒᵖ ∧ ¬ ElementaryCotopos (Over (Opposite.op (PUnit : Type)))) ∧
    ¬ ElementaryCotopos Type := by
  sorry

end OMA.S_mo_394098
