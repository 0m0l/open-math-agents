import Mathlib

/-!
# When a monad unit is the equalizer of its two iterates

Source: https://mathoverflow.net/questions/354480
Credit: @marcusbuffett

For any adjunction L ⊣ R with unit η, the unit at Y is the equalizer
of η at RLY and RL applied to η at Y precisely when every map
LX → LY that respects the canonical coactions comes uniquely from
a map X → Y. For a monad, take its free–forgetful adjunction.
-/

namespace OMA.S_mo_354480

open CategoryTheory Limits

universe u v u' v'

def unitFork {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (Y : C) :
    Fork (a.unit.app (R.obj (L.obj Y))) (R.map (L.map (a.unit.app Y))) :=
  Fork.ofι (a.unit.app Y) (a.unit.naturality (a.unit.app Y))

theorem main :
    ∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
      (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R) (Y : C),
      Nonempty (IsLimit (unitFork a Y)) ↔
        ∀ (X : C) (g : L.obj X ⟶ L.obj Y),
          g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) →
            ∃! f : X ⟶ Y, L.map f = g := by
  sorry

end OMA.S_mo_354480
