import Mathlib

namespace OMA.S_mo_187009

theorem main :
    ∀ {α : Type*} [DecidableEq α] (S P : Finset α) (ε : α → ℤ) (σ : α → α),
      P ⊆ S →
      (∀ a ∈ S, |ε a| = 1) →
      (∀ a ∈ P, σ a ∈ P) →
      (∀ a ∈ P, σ (σ a) = a) →
      (∀ a ∈ P, ε (σ a) = -ε a) →
      (|∑ a ∈ S, ε a| : ℤ) ≤ ((S \ P).card : ℤ) := by
  sorry

end OMA.S_mo_187009
