import Mathlib

/-! # Help with a step in Dubuc's adjoint triangle theorem
https://mathoverflow.net/questions/500554 -/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_500554

universe vA vB vC uA uB uC

theorem main : ∀ {A : Type uA} {B : Type uB} {C : Type uC}
    [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
    [HasCoequalizers A] (R : A ⥤ B) (U : B ⥤ C) (F : C ⥤ B) (F' : C ⥤ A)
    (adj : F ⊣ U) (_adj' : F' ⊣ R ⋙ U)
    (_h : ∀ X : B, IsColimit (Cofork.ofπ (adj.counit.app X)
      (adj.counit.naturality (adj.counit.app X)))),
    Epi (Functor.whiskerLeft R adj.counit) := by sorry

end OMA.S_mo_500554
