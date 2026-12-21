import Mathlib

/-!
# Colimits in the category of algebras for a colimit-preserving monad

Source: https://mathoverflow.net/questions/310752

In the discussion of constructing colimits of algebras for a monad, the top comment notes the
fundamental 1-categorical baseline: if a monad `T` on a category `C` preserves colimits of shape
`J` (and `C` has colimits of shape `J`), then the category `Monad.Algebra T` of `T`-algebras has
colimits of shape `J`, and the forgetful functor `Monad.forget T` preserves colimits of shape `J`.
-/

namespace OMA.S_mo_310752

open CategoryTheory CategoryTheory.Limits

/-- If `C` has colimits of shape `J` and a monad `T` on `C` preserves colimits of shape `J`,
then `Monad.Algebra T` has colimits of shape `J` and `Monad.forget T` preserves them. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] (J : Type) [Category.{0} J]
      [HasColimitsOfShape J C] (T : Monad C) [PreservesColimitsOfShape J (T : C ⥤ C)],
      HasColimitsOfShape J (Monad.Algebra T) ∧
        PreservesColimitsOfShape J (Monad.forget T) := by
  sorry

end OMA.S_mo_310752
