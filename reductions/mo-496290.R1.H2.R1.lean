import OMAReductions.R_mo_496290_R1

namespace OMA.R_mo_496290_R1_H2_R1

open OMA.S_mo_496290 (IsCollineation IsLenzBarlottiTypeI6)

/-- Finite non-point-transitive Lenz-Barlotti type I.6 plane. -/
def H1 : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    Finite P ∧ IsLenzBarlottiTypeI6 P L ∧
      ¬ (∀ p q : P, ∃ (σ : P ≃ P) (τ : L ≃ L), IsCollineation σ τ ∧ σ p = q)

/-- Infinite non-point-transitive Lenz-Barlotti type I.6 plane. -/
def H2 : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    Infinite P ∧ IsLenzBarlottiTypeI6 P L ∧
      ¬ (∀ p q : P, ∃ (σ : P ≃ P) (τ : L ≃ L), IsCollineation σ τ ∧ σ p = q)

theorem main : H1 → H2 → OMA.R_mo_496290_R1.H2 := by
  intro h1 _
  rcases h1 with ⟨P, L, inc, plane, _, hI6, hnp⟩
  exact ⟨P, L, inc, plane, hI6, hnp⟩

end OMA.R_mo_496290_R1_H2_R1
