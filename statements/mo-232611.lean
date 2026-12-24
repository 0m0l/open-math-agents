import Mathlib

namespace OMA.S_mo_232611

/-- For two rings `R₁, R₂` (such as the preprojective algebras of two Dynkin quivers, whose
disjoint union has preprojective algebra `R₁ × R₂`), if the full subcategory of projective
`Rᵢ`-modules is equivalent to a category `Dᵢ` for `i = 1, 2`, then the full subcategory of
projective `(R₁ × R₂)`-modules is equivalent to the product category `D₁ × D₂`. -/
theorem main :
    ∀ (R₁ R₂ : Type) [Ring R₁] [Ring R₂]
      (D₁ D₂ : Type) [CategoryTheory.Category.{0} D₁] [CategoryTheory.Category.{0} D₂],
      Nonempty (CategoryTheory.ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{0} R₁ => Module.Projective R₁ M) ≌ D₁) →
      Nonempty (CategoryTheory.ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{0} R₂ => Module.Projective R₂ M) ≌ D₂) →
      Nonempty (CategoryTheory.ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{0} (R₁ × R₂) => Module.Projective (R₁ × R₂) M) ≌ D₁ × D₂) := by
  sorry

end OMA.S_mo_232611
