import Mathlib

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_271013

theorem main :
    ∀ (C : Type) [SmallCategory C] [MonoidalCategory C]
      (A M M_dual : C)
      (μ : A ⊗ A ⟶ A) (η : 𝟙_ C ⟶ A)
      (ρ : A ⊗ M ⟶ M)
      (ev : M_dual ⊗ M ⟶ 𝟙_ C) (coev : 𝟙_ C ⟶ M ⊗ M_dual),
      ((η ▷ M) ≫ ρ = (λ_ M).hom) →
      ((μ ▷ M) ≫ ρ = (α_ A A M).hom ≫ (A ◁ ρ) ≫ ρ) →
      ((ρ_ M_dual).inv ≫ (M_dual ◁ coev) ≫ (α_ M_dual M M_dual).inv ≫
        (ev ▷ M_dual) ≫ (λ_ M_dual).hom = 𝟙 M_dual) →
      ((λ_ M).inv ≫ (coev ▷ M) ≫ (α_ M M_dual M).hom ≫
        (M ◁ ev) ≫ (ρ_ M).hom = 𝟙 M) →
      ∃ act : M_dual ⊗ A ⟶ M_dual,
        ((M_dual ◁ η) ≫ act = (ρ_ M_dual).hom) ∧
        ((M_dual ◁ μ) ≫ act = (α_ M_dual A A).inv ≫ (act ▷ A) ≫ act) := by
  sorry

end OMA.S_mo_271013
