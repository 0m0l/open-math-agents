import Mathlib

/-!
# Conservativity of `C ↦ (Core C, Core (Arrow C))`

Source: https://mathoverflow.net/questions/313748

In the discussion of testing equivalences of categories via their underlying groupoids (Comment 10),
it is recalled that the assignment `C ↦ (Core C, Core (Arrow C))` is conservative: a functor
`F : C ⥤ D` is an equivalence of categories if both `F.core : Core C ⥤ Core D` and
`F.mapArrow.core : Core (Arrow C) ⥤ Core (Arrow D)` are equivalences.
-/

namespace OMA.S_mo_313748

open CategoryTheory

/-- If a functor `F : C ⥤ D` induces equivalences on both `Core C ⥤ Core D` and
`Core (Arrow C) ⥤ Core (Arrow D)`, then `F` itself is an equivalence of categories. -/
theorem main :
    ∀ {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D),
      F.core.IsEquivalence → F.mapArrow.core.IsEquivalence → F.IsEquivalence := by
  sorry

end OMA.S_mo_313748
