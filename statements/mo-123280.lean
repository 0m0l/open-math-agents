import Mathlib

/-!
# Universal arrows extend uniquely to a right adjoint (Mac Lane, Theorem IV.1.2)

Source: https://mathoverflow.net/questions/123280 (Is hypercompletion functorial?), the first
comment under the question: in 1-category theory, a universal property of objects like that of
HTT 6.5.2.13 implies a unique way to extend the operation to a functor that is a right adjoint
(Theorem IV.1.2 in "Categories for the working mathematician").

Credit: @yhay81

Conventions. Only the 1-categorical statement cited in the comment is stated. `L : C ⥤ D` is a
functor; for each object `Y` of `D` we are given an object `R₀ Y` of `C` and an arrow
`ε Y : L (R₀ Y) ⟶ Y` that is universal from `L` to `Y`: every `f : L X ⟶ Y` factors as
`L.map f' ≫ ε Y` for a unique `f' : X ⟶ R₀ Y`. Then:

1. the assignment `R₀` extends in exactly one way to maps `R g : R₀ Y ⟶ R₀ Y'` making `ε`
   natural (`L.map (R g) ≫ ε Y' = ε Y ≫ g`);
2. there is a functor `R : D ⥤ C` with `R.obj Y = R₀ Y` and an adjunction `L ⊣ R` whose counit
   at `Y` is `ε Y` (compared with `HEq`, since the two types agree only after `R.obj Y = R₀ Y`).

Categories are small (`SmallCategory`). Not stated: the question's actual subject, the
functoriality of hypercompletion of ∞-topoi.
-/

namespace OMA.S_mo_123280

open CategoryTheory

theorem main :
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (L : C ⥤ D) (R₀ : D → C)
      (ε : ∀ Y : D, L.obj (R₀ Y) ⟶ Y),
      (∀ (X : C) (Y : D) (f : L.obj X ⟶ Y), ∃! f' : X ⟶ R₀ Y, L.map f' ≫ ε Y = f) →
      (∃! Rmap : ∀ Y Y' : D, (Y ⟶ Y') → (R₀ Y ⟶ R₀ Y'),
          ∀ (Y Y' : D) (g : Y ⟶ Y'), L.map (Rmap Y Y' g) ≫ ε Y' = ε Y ≫ g) ∧
      ∃ (R : D ⥤ C) (adj : L ⊣ R), (∀ Y, R.obj Y = R₀ Y) ∧
        ∀ Y, HEq (adj.counit.app Y) (ε Y) := by
  sorry

end OMA.S_mo_123280
