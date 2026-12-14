import Mathlib

/-!
# Is the simplicial objects functor a comonad?

Source: https://mathoverflow.net/questions/306648 (asked by SimplySet)
Credit: formalized by @fabiengrilleau

Let `T = [Δᵒᵖ, -] : Cat → Cat` be the functor sending a category `X` to the category of simplicial
objects in `X`. The asker tries to construct a counit `T ⇒ Id` and a comultiplication `T ⇒ T ∘ T`
making `T` a comonad (the comultiplication should be a "diagonal" map, simplicial into
bisimplicial), cannot find the counit, and asks how to make this construction work; the title asks
whether `T` is a comonad.

No answer was posted when the page and its 6 comments were read on 2026-11-30 UTC. One comment sees
a monad structure on `T` (unit: constant simplicial objects) but no comonad structure, and recalls
the décalage comonad on the augmented version `[Δₐᵒᵖ, -]`. Another notes that, by the 2-Yoneda
lemma, every natural counit is evaluation at the object `ε_{Δᵒᵖ}(id)`. The answer below (no) and
its proof are this submission's own.

Formalization. `Cat.{0, 0}` is Mathlib's (1-)category of small categories and functors, and
`T X = SimplexCategoryᵒᵖ ⥤ X`, a functor `F : X ⥤ Y` acting by composition `S ↦ S ⋙ F`. A comonad
is Mathlib's `Comonad`: natural transformations `ε : T ⟶ 𝟭` and `δ : T ⟶ T ⋙ T` satisfying the two
counit laws and coassociativity, all as equalities. The statement says that no comonad on `Cat` has
`T` as its underlying functor. Weaker 2-categorical notions (pseudo-comonads, laws holding only up
to isomorphism) are not covered.
-/

namespace OMA.S_mo_306648

open CategoryTheory

/-- The simplicial objects functor `T = [Δᵒᵖ, -] : Cat → Cat`. -/
def T : Cat.{0, 0} ⥤ Cat.{0, 0} where
  obj X := Cat.of (SimplexCategoryᵒᵖ ⥤ X)
  map F := ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F.toFunctor).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ¬ ∃ G : Comonad Cat.{0, 0}, G.toFunctor = T := by
  sorry

end OMA.S_mo_306648
