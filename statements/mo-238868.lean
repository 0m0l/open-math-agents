import Mathlib

namespace OMA.S_mo_238868

def HasBoundedCommutator {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H) (a : H →L[ℂ] H) : Prop :=
  ∃ h : ∀ x : dom, a x.1 ∈ dom,
    ∃ T : H →L[ℂ] H, ∀ x : dom, T x.1 = D ⟨a x.1, h x⟩ - a (D x)

theorem main :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (dom : Submodule ℂ H) (D : dom →ₗ[ℂ] H),
      (∃ A_max : StarSubalgebra ℂ (H →L[ℂ] H),
        (∀ a : H →L[ℂ] H, a ∈ A_max ↔
          HasBoundedCommutator dom D a ∧ HasBoundedCommutator dom D (star a)) ∧
        ∀ A : StarSubalgebra ℂ (H →L[ℂ] H),
          (∀ a ∈ A, HasBoundedCommutator dom D a) →
            A ≤ A_max ∧ ∀ B : StarSubalgebra ℂ (H →L[ℂ] H), B ≤ A →
              ∀ b ∈ B, HasBoundedCommutator dom D b) := by
  sorry

end OMA.S_mo_238868
