import Mathlib

/-!
# Local smallness of the stalkwise homotopy localization

Source: https://mathoverflow.net/questions/468408

For any topological space X and coefficient ring k, localize the homotopy
category of bounded-below cochain complexes of sheaves of k-modules on X at
the maps that are homotopy equivalences on every stalk. Is the resulting
category locally small?

We state the affirmative answer. The homotopy category uses integer
cohomological degrees and an object-dependent lower bound. At each point we
test invertibility in the homotopy category of complexes of k-modules, which
allows the inverse and both homotopies to depend on the point. This is the
class of maps whose cones are contractible on all stalks. The statement
requires the localized homs to be small in the universe of the original homs.
-/

open CategoryTheory

namespace OMA.S_mo_468408

universe u

abbrev Sheaves (X : TopCat.{u}) (k : Type u) [Ring k] :=
  TopCat.Sheaf (ModuleCat.{u} k) X

noncomputable abbrev stalk {X : TopCat.{u}} (k : Type u) [Ring k] (x : X) :
    Sheaves X k ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

noncomputable def stalkwiseEquiv (X : TopCat.{u}) (k : Type u) [Ring k] :
    MorphismProperty (HomotopyCategory.Plus (Sheaves X k)) :=
  fun _ _ f => ∀ x : X, IsIso (((stalk k x).mapHomotopyCategoryPlus).map f)

/-- The localization at the stalkwise homotopy equivalences has small homs. -/
theorem main :
    ∀ (X : TopCat.{u}) (k : Type u) [Ring k]
      (A B : HomotopyCategory.Plus (Sheaves X k)),
    Localization.HasSmallLocalizedHom.{u} (stalkwiseEquiv X k) A B := by
  sorry

end OMA.S_mo_468408
