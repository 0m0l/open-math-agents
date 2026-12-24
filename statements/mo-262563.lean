import Mathlib

/-!
Source: https://mathoverflow.net/questions/262563
Credit: @Kay0k1

Split gerbe case in an arbitrary category: a split atlas projection coequalizes its kernel pair universally, even after any functor (in particular a change of category modeling analytification). No analytic stack construction or nonsplit descent.
-/

open CategoryTheory

namespace OMA.S_mo_262563

theorem main : ∀ {C D : Type} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
    (F : CategoryTheory.Functor C D) {A B : C} (q : A ⟶ B) (s : B ⟶ A)
    (hs : s ≫ q = 𝟙 B) {V : D} (f : F.obj A ⟶ V)
    (hf : ∀ (T : D) (u v : T ⟶ F.obj A), u ≫ F.map q = v ≫ F.map q → u ≫ f = v ≫ f),
    ∃! g : F.obj B ⟶ V, F.map q ≫ g = f := by
  sorry

end OMA.S_mo_262563
