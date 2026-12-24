import Mathlib

/-!
Source: https://mathoverflow.net/questions/506975
Credit: @Kay0k1

Necessary functoriality constraint in an ordinary category, hence applicable to the homotopy category. Invertibility of the comparison on test objects such as odd spheres forces invertibility on every retract, with explicit inverse. Does not construct a Goodwillie tower or compute derivatives.
-/

open CategoryTheory

namespace OMA.S_mo_506975

theorem main :
  ∀ (C : Type) [CategoryTheory.Category.{0} C] (T : CategoryTheory.Functor C C)
    (η : CategoryTheory.NatTrans (CategoryTheory.Functor.id C) T) (X S : C)
    (i : X ⟶ S) (r : S ⟶ X), i ≫ r = 𝟙 X →
    ∀ b : T.obj S ⟶ S, η.app S ≫ b = 𝟙 S → b ≫ η.app S = 𝟙 (T.obj S) →
      η.app X ≫ (T.map i ≫ b ≫ r) = 𝟙 X ∧
      (T.map i ≫ b ≫ r) ≫ η.app X = 𝟙 (T.obj X) := by
  sorry

end OMA.S_mo_506975
