import Mathlib

/-!
# Calabi–Yau structures on dg-categories
Source: https://mathoverflow.net/questions/364432

The post asks whether the dg category of all fibrant-cofibrant modules of a
smooth left Calabi–Yau dg algebra is automatically a Calabi–Yau A∞ category,
and whether its homotopy category is at least Calabi–Yau. Both answers are no.

The counterexample is the ground-field dg algebra ℚ in degree zero. Its
enveloping algebra is ℚ and its diagonal is rank-one free, so the inverse
dualizing complex is computed by the linear dual of ℚ in degree zero. Over a
field, all cochain complexes are fibrant-cofibrant in the projective model
structure, and the homotopy category is the category modulo chain homotopy.

The theorem verifies the dualizing identification and rules out the cyclic
nondegenerate trace pairings required for a Calabi–Yau homotopy category in
every integer degree. A Calabi–Yau A∞ structure induces such trace pairings
on cohomology, so the same obstruction answers the first question as well.
There is no posted answer.
-/

namespace OMA.S_mo_364432

open CategoryTheory

abbrev H := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

theorem main :
    Nonempty (Module.Dual ℚ ℚ ≃ₗ[ℚ] ℚ) ∧
    ∀ n : ℤ,
      ¬ ∃ tr : (X : H) → (X ⟶ (shiftFunctor H n).obj X) →ₗ[ℚ] ℚ,
        (∀ (X Y : H) (f : X ⟶ Y) (g : Y ⟶ (shiftFunctor H n).obj X),
          tr X (f ≫ g) = tr Y (g ≫ (shiftFunctor H n).map f)) ∧
        (∀ (X Y : H) (f : X ⟶ Y), f ≠ 0 →
          ∃ g : Y ⟶ (shiftFunctor H n).obj X, tr X (f ≫ g) ≠ 0) := by
  sorry

end OMA.S_mo_364432
