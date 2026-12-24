import Mathlib

namespace OMA.S_mo_354110

def IsDifferential {A : Type} [Ring A] [Algebra ℚ A]
    (𝒜 : ℤ → Submodule ℚ A) (d : A →ₗ[ℚ] A) : Prop :=
  (∀ n x, x ∈ 𝒜 n → d x ∈ 𝒜 (n + 1)) ∧
  (∀ x, d (d x) = 0) ∧
  (∀ n x y, x ∈ 𝒜 n → d (x * y) = d x * y + ((-1 : ℚ) ^ n) • (x * d y))

def IsChainHomotopyEquiv {A : Type} [Ring A] [Algebra ℚ A]
    (𝒜 : ℤ → Submodule ℚ A) (d₁ d₂ : A →ₗ[ℚ] A) : Prop :=
  ∃ (f g h₁ h₂ : A →ₗ[ℚ] A),
    (∀ n x, x ∈ 𝒜 n → f x ∈ 𝒜 n) ∧
    (∀ n x, x ∈ 𝒜 n → g x ∈ 𝒜 n) ∧
    (∀ n x, x ∈ 𝒜 n → h₁ x ∈ 𝒜 (n - 1)) ∧
    (∀ n x, x ∈ 𝒜 n → h₂ x ∈ 𝒜 (n - 1)) ∧
    (∀ x, f (d₁ x) = d₂ (f x)) ∧
    (∀ x, g (d₂ x) = d₁ (g x)) ∧
    (∀ x, g (f x) - x = d₁ (h₁ x) + h₁ (d₁ x)) ∧
    (∀ x, f (g x) - x = d₂ (h₂ x) + h₂ (d₂ x))

theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℚ A]
      (𝒜 : ℤ → Submodule ℚ A) [DirectSum.Decomposition 𝒜]
      (d : A →ₗ[ℚ] A), IsDifferential 𝒜 d → d ≠ 0 →
      Set.Infinite { d' : A →ₗ[ℚ] A | IsDifferential 𝒜 d' ∧ IsChainHomotopyEquiv 𝒜 d d' } := by
  sorry

end OMA.S_mo_354110
