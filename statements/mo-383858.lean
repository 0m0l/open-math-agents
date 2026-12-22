import Mathlib

namespace OMA.S_mo_383858

theorem main :
    ∀ {α : Type*} [BooleanAlgebra α] [Nontrivial α],
      ¬ ∃ A : α → α,
        (∀ τ : α, τ ≠ ⊥ → τ ⊓ A τ ≠ ⊥ ∧ τ ⊓ (A τ)ᶜ ≠ ⊥) ∧
        (∀ τ σ : α, τ ≤ σ → A τ ≤ A σ) := by
  sorry

end OMA.S_mo_383858
