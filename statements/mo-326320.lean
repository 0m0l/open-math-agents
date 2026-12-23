import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# A cone is a sublimit iff its comparison map to the limit is a monomorphism

Source: https://mathoverflow.net/questions/326320 (comment on the question:
"if the limit exists then a cone is a sublimit just when its comparison map to the limit is a
monomorphism").

For small categories `J, C` (`[Category.{0} J] [Category.{0} C]`), a functor `F : J ⥤ C`, a limit
cone `t : Limits.Cone F` (`ht : Limits.IsLimit t`), and any cone `c : Limits.Cone F`, `c` is a
sublimit (uniqueness without existence in the universal property) when for every object `W : C`
and morphisms `f g : W ⟶ c.pt`, `(∀ j : J, f ≫ c.π.app j = g ≫ c.π.app j) → f = g`. The theorem
states that this holds if and only if the comparison morphism `ht.lift c : c.pt ⟶ t.pt` is a
monomorphism (`Mono (ht.lift c)`).

Credit: @yhay81

Not stated here: terminology for left/right-sided products (the main question) or the presheaf
characterization when the limit does not exist.
-/

namespace OMA.S_mo_326320

open CategoryTheory Limits

/-- A cone `c` over `F` is a sublimit (its leg family is jointly monic) if and only if its
comparison morphism `ht.lift c` to a limit cone `t` is a monomorphism. -/
theorem main :
    ∀ (J C : Type) [Category.{0} J] [Category.{0} C] (F : J ⥤ C)
      (t : Cone F) (ht : IsLimit t) (c : Cone F),
      (∀ (W : C) (f g : W ⟶ c.pt), (∀ j : J, f ≫ c.π.app j = g ≫ c.π.app j) → f = g) ↔
        Mono (ht.lift c) := by
  sorry

end OMA.S_mo_326320
