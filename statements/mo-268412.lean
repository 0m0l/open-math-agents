import Mathlib

/-!
# A well pointed inclusion induces injection of pointed homotopy classes

Source: MathOverflow (not formalized)
Credit: @stoyanov-x

The source asks whether the well-pointedness injection for pointed topological
spaces extends to an arbitrary model category.  A pointed object is represented
as an object of `Under (⊥_ C)`.  The homotopy category is formed by formally
inverting weak equivalences, both in `C` and in the pointed object category.
-/

open CategoryTheory Limits HomotopicalAlgebra

universe v u

namespace OMA.S_mo_268412

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasInitial C]

/-- The canonical forgetful functor from the homotopy category of pointed
objects to the ordinary homotopy category. -/
noncomputable def forgetPointedHoCat :
    MorphismProperty.Localization
        (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)) ⥤
      MorphismProperty.Localization (weakEquivalences C) :=
  Localization.Construction.lift
    (Under.forget (⊥_ C) ⋙ (weakEquivalences C).Q) (by
      intro X Y f hf
      simpa [MorphismProperty.under] using
        (weakEquivalences C).Q_inverts f.right hf)

/-- In any model category with an initial object, forgetting the pointing gives
an injection on homotopy classes whenever the source basepoint is a cofibration. -/
theorem main :
    ∀ X Y : Under (⊥_ C), Cofibration X.hom →
      Function.Injective
        (fun f :
          (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)).Q.obj X ⟶
            (MorphismProperty.under (weakEquivalences C) (X := ⊥_ C)).Q.obj Y =>
          (forgetPointedHoCat (C := C)).map f) := by
  sorry

end OMA.S_mo_268412