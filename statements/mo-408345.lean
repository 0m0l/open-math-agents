import Mathlib
namespace OMA.S_mo_408345

open CategoryTheory

theorem main :
    ∀ {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {U : D ⥤ C}
      (adj : F ⊣ U),
      (∀ {A A' : C} {B B' : D} (i : A ⟶ A') (r : A ⟶ U.obj B)
        (j : B ⟶ B') (s : A' ⟶ U.obj B'),
        (r ≫ U.map j = i ≫ s ↔
          (adj.homEquiv A B).symm r ≫ j =
            F.map i ≫ (adj.homEquiv A' B').symm s)) ∧
      ((∀ {X Y : C} (f g : X ⟶ Y), F.map f = F.map g → f = g) ↔
        ∀ X : C, Mono (adj.unit.app X)) := by
  sorry

end OMA.S_mo_408345
