import Mathlib

/-!
Source: https://mathoverflow.net/questions/480761
Credit: @Kay0k1

Categorical reduction: if the two concordances admitting reverse concordances are identified up to isotopy, their inverses agree and both composites are cylinders. Does not identify units with ambient isotopies.
-/

open CategoryTheory
namespace OMA.S_mo_480761

theorem main :
  ∀ (C : Type) [CategoryTheory.Category.{0} C] (X Y : C) (f : X ⟶ Y) (g h : Y ⟶ X),
    f ≫ g = 𝟙 X → h ≫ f = 𝟙 Y → g = h ∧ CategoryTheory.IsIso f := by
  sorry

end OMA.S_mo_480761
