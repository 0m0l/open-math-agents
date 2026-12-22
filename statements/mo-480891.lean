import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Yoneda

/-!
# Equivalence of the two definitions of compact objects via the covariant Yoneda functor

Source: https://mathoverflow.net/questions/480891

Credit: @yhay81

The question asks whether two definitions of compact objects are equivalent:
1. (HTT) The covariant Yoneda functor `j(X) = Hom(X, -) : C ⥤ Type` preserves filtered
   colimits (`PreservesFilteredColimits`).
2. (KNP) For every filtered diagram `D : J ⥤ C` admitting a colimit, the canonical
   comparison map `colim_j Hom(X, D j) → Hom(X, colim_j D j)` (`colimit.post D (j X)`)
   is an isomorphism.

We prove for any locally small category `C` (`SmallCategory C`) and object `X : C` that
these two definitions are literally equivalent: `coyoneda.obj (op X)` preserves filtered
colimits if and only if for every small filtered category `J` and diagram `D : J ⥤ C` with
a colimit, the canonical comparison morphism `colimit.post D (coyoneda.obj (op X))` is an
isomorphism.
-/

namespace OMA.S_mo_480891

open CategoryTheory CategoryTheory.Limits Opposite

theorem main :
    ∀ (C : Type) [SmallCategory C] (X : C),
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) ↔
        ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ C) [HasColimit D],
          IsIso (colimit.post D (coyoneda.obj (op X))) := by
  sorry

end OMA.S_mo_480891
