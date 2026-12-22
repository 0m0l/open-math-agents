import Mathlib
/-! # Higher Composition laws
Source: https://mathoverflow.net/questions/83728
In the Dedekind-domain case finite free over ℤ, represent an oriented fractional
ideal by its underlying ideal and an orientation sign in ℤˣ. Its signed norm
is its absolute norm times that sign. A triple is balanced when its product
is contained in R and the product of its signed norms is 1. The theorem
identifies these conditions with product ideal R and product orientation +1.
-/
namespace OMA.S_mo_83728
theorem main : ∀ (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K]
    [IsFractionRing R K]
    (I₁ I₂ I₃ : FractionalIdeal (nonZeroDivisors R) K) (s₁ s₂ s₃ : ℤˣ),
    (I₁ * I₂ * I₃ ≤ 1 ∧
      (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) = 1) ↔
    (I₁ * I₂ * I₃ = 1 ∧ s₁ * s₂ * s₃ = 1) := by sorry
end OMA.S_mo_83728
