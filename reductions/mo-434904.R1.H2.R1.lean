import OMAReductions.R_mo_434904_R1

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_434904

namespace OMA.R_mo_434904_R1_H2_R1

/-- Group-theoretical case: the source category `C` is pointed. -/
def H1 : Prop :=
  ∀ (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    (D : Type) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D],
    IsSphericalFusionCategory C → IsSphericalFusionCategory D →
    AreMoritaEquivalent C D → HasFrobeniusProperty C →
    (∀ X : C, Simple X → ∃ Y : C,
      Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)) →
    (¬ (∀ X : D, Simple X → ∃ Y : D,
      Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D))) →
    HasFrobeniusProperty D

/-- General case: neither `C` nor `D` is pointed. -/
def H2 : Prop :=
  ∀ (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    (D : Type) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D],
    IsSphericalFusionCategory C → IsSphericalFusionCategory D →
    AreMoritaEquivalent C D → HasFrobeniusProperty C →
    (¬ (∀ X : C, Simple X → ∃ Y : C,
      Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C))) →
    (¬ (∀ X : D, Simple X → ∃ Y : D,
      Nonempty (X ⊗ Y ≅ 𝟙_ D) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ D))) →
    HasFrobeniusProperty D

theorem main : H1 → H2 → OMA.R_mo_434904_R1.H2 := by
  classical
  intro h1 h2 C _ _ _ _ _ _ _ D _ _ _ _ _ _ _ hC hD hM hF hnpD
  by_cases hpC : ∀ X : C, Simple X → ∃ Y : C,
      Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)
  · exact h1 C D hC hD hM hF hpC hnpD
  · exact h2 C D hC hD hM hF hpC hnpD

end OMA.R_mo_434904_R1_H2_R1
