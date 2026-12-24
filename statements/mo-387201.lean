import Mathlib

namespace OMA.S_mo_387201

theorem main :
    ∀ (R : Type) [Ring R] (M : Type) [AddCommMonoid M] (n : ℕ) (hn : 0 < n)
      (τ₁ τ₂ : Matrix (Fin n) (Fin n) R →+ M),
      (∀ A B : Matrix (Fin n) (Fin n) R, τ₁ (A * B) = τ₁ (B * A)) →
      (∀ A B : Matrix (Fin n) (Fin n) R, τ₂ (A * B) = τ₂ (B * A)) →
      (∀ a : R, τ₁ (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ a) = τ₂ (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ a)) →
      τ₁ = τ₂ := by
  sorry

end OMA.S_mo_387201
