import OMAReductions.R_mo_306718_R1

namespace OMA.R_mo_306718_R1_H2_R1

open OMA.S_mo_306718 (IsS2 IsCohenMacaulay)

/-- Integral domain case (`IsDomain A`). -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
    IsDomain A → IsS2 A →
    (¬ ∃ f : Polynomial ℂ, f ≠ 0 ∧
      Nonempty ((Polynomial ℂ ⧸ Ideal.span ({f} : Set (Polynomial ℂ))) ≃ₐ[ℂ] A)) →
    ∃ (B : Type) (ringStructure : CommRing B),
      letI := ringStructure
      ∃ algebraStructure : Algebra ℂ B,
        letI := algebraStructure
        Algebra.FiniteType ℂ B ∧
          ∃ b : B, b ≠ 0 ∧ b ∈ nonZeroDivisors B ∧
            Nonempty ((B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A) ∧
            IsCohenMacaulay (Localization.Away b)

/-- Non-domain case (`¬ IsDomain A`). -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
    ¬ IsDomain A → IsS2 A →
    (¬ ∃ f : Polynomial ℂ, f ≠ 0 ∧
      Nonempty ((Polynomial ℂ ⧸ Ideal.span ({f} : Set (Polynomial ℂ))) ≃ₐ[ℂ] A)) →
    ∃ (B : Type) (ringStructure : CommRing B),
      letI := ringStructure
      ∃ algebraStructure : Algebra ℂ B,
        letI := algebraStructure
        Algebra.FiniteType ℂ B ∧
          ∃ b : B, b ≠ 0 ∧ b ∈ nonZeroDivisors B ∧
            Nonempty ((B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A) ∧
            IsCohenMacaulay (Localization.Away b)

theorem main : H1 → H2 → OMA.R_mo_306718_R1.H2 := by
  intro h1 h2 A _ _ _ hS2 hnp
  by_cases hd : IsDomain A
  · exact h1 A hd hS2 hnp
  · exact h2 A hd hS2 hnp

end OMA.R_mo_306718_R1_H2_R1
