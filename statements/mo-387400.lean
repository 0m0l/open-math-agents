import Mathlib

/-!
Source: https://mathoverflow.net/questions/387400
Credit: @Kay0k1

Homotopy obstruction for any inclusion with a detecting projection, applicable to mapping cylinders. If restriction of a continuous projection is homotopic to a non-null map, the inclusion cannot contract. Does not construct the nonzero sphere class or a simplicial model.
-/

namespace OMA.S_mo_387400

theorem main :
  ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : X → Y) (p : Y → Z) (f : X → Z), Continuous p →
    (∃ H : unitInterval × X → Z, Continuous H ∧ (∀ x, H (0,x) = f x) ∧ (∀ x, H (1,x) = p (i x))) →
    (¬ ∃ z : Z, ∃ F : unitInterval × X → Z, Continuous F ∧ (∀ x, F (0,x) = f x) ∧ (∀ x, F (1,x) = z)) →
    ¬ ∃ y : Y, ∃ G : unitInterval × X → Y, Continuous G ∧ (∀ x, G (0,x) = i x) ∧ (∀ x, G (1,x) = y) := by
  sorry

end OMA.S_mo_387400
