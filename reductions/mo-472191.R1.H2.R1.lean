import OMAReductions.R_mo_472191_R1

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_472191 (IsFusionCategory IsIntegral IsIsingType)

namespace OMA.R_mo_472191_R1_H2_R1

/-- Minimal invertible group case: `Units (Skeleton C)` has order `2`. -/
def H1 : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
    (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
    (_ : RigidCategory C) (_ : BraidedCategory C),
    IsFusionCategory C ∧ IsIntegral C ∧ IsIsingType C ∧
      Finite (Units (Skeleton C)) ∧ Nat.card (Units (Skeleton C)) = 2

/-- Larger even invertible group case: `Units (Skeleton C)` has even order strictly greater than `2`. -/
def H2 : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
    (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
    (_ : RigidCategory C) (_ : BraidedCategory C),
    IsFusionCategory C ∧ IsIntegral C ∧ IsIsingType C ∧
      Finite (Units (Skeleton C)) ∧ Even (Nat.card (Units (Skeleton C))) ∧
      2 < Nat.card (Units (Skeleton C))

theorem main : H1 → H2 → OMA.R_mo_472191_R1.H2 := by
  intro _ h2
  rcases h2 with ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht, hfin, heven, _⟩
  exact ⟨C, c, a, l, m, p, ml, r, b, hf, hi, ht, hfin, heven⟩

end OMA.R_mo_472191_R1_H2_R1
