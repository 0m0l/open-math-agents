import Mathlib

namespace OMA.S_mo_264829

theorem main :
    ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
      (f : A →ₗ[ℤ] B),
      Function.Bijective (LinearMap.rTensor ℚ f) →
      (Function.Bijective f ↔
        (∀ (a : A), (∃ n : ℕ, n ≠ 0 ∧ n • a = 0) → f a = 0 → a = 0) ∧
        (∀ (b : B), (∃ n : ℕ, n ≠ 0 ∧ n • b ∈ Set.range f) → b ∈ Set.range f)) := by
  sorry

end OMA.S_mo_264829
