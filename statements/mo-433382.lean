import Mathlib

namespace OMA.S_mo_433382

theorem main :
    ∀ (X : CategoryTheory.Functor SimplexCategory Type),
      Nonempty (CategoryTheory.Limits.limit X ≃
        {x : X.obj (SimplexCategory.mk 0) //
          X.map (SimplexCategory.δ (n := 0) 0) x =
          X.map (SimplexCategory.δ (n := 0) 1) x}) := by
  sorry

end OMA.S_mo_433382
