import Mathlib

/-!
# Herr Complex of Commuting (phi, gamma)-Modules and Euler Characteristic

Source: https://mathoverflow.net/questions/77170 (question body recalling Herr's
complex computing Galois cohomology of a `p`-adic representation from its
`(phi, Gamma)`-module).

This statement formalizes the exact homological core of Herr's complex:
for any commutative ring `R`, any `R`-module `D`, and any two commuting
`R`-linear endomorphisms `φ, γ : D →ₗ[R] D` (`φ.comp γ = γ.comp φ`), define
- `d₀ : D →ₗ[R] D × D := fun x ↦ ((φ - 1) x, (γ - 1) x)`
- `d₁ : D × D →ₗ[R] D := fun p ↦ (γ - 1) p.1 - (φ - 1) p.2`.
Then:
1. **`d₁.comp d₀ = 0`** (Herr's sequence `D → D × D → D` is a cochain complex,
   so `LinearMap.range d₀ ≤ LinearMap.ker d₁`).
2. **`H⁰ = ker d₀` recovers simultaneous invariants:**
   `x ∈ LinearMap.ker d₀ ↔ φ x = x ∧ γ x = x`.
3. **Vanishing Euler characteristic (`h⁰ - h¹ + h² = 0`):**
   when `R` is a field and `D` is finite-dimensional (`Module.Finite R D`),
   `finrank R (ker d₀) + finrank R (D ⧸ range d₁) = finrank R (ker d₁ ⧸ (range d₀).comap (ker d₁).subtype)`
   (equivalently `h⁰ - h¹ + h² = 0` in `ℤ`, matching the local Euler-Poincare
   formula for `D` of dimension `d`).

What is not formalized: Fontaine's equivalence of categories between etale
`(phi, Gamma)`-modules and `p`-adic representations, or Herr's isomorphism with
continuous Galois cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_77170

theorem main : (∀ (R D : Type) [CommRing R] [AddCommGroup D] [Module R D] (φ γ : D →ₗ[R] D), φ.comp γ = γ.comp φ → let d₀ : D →ₗ[R] D × D := (φ - LinearMap.id).prod (γ - LinearMap.id); let d₁ : D × D →ₗ[R] D := (γ - LinearMap.id).comp (LinearMap.fst R D D) - (φ - LinearMap.id).comp (LinearMap.snd R D D); d₁.comp d₀ = 0 ∧ LinearMap.range d₀ ≤ LinearMap.ker d₁ ∧ ∀ x : D, x ∈ LinearMap.ker d₀ ↔ φ x = x ∧ γ x = x) ∧ (∀ (F D : Type) [Field F] [AddCommGroup D] [Module F D] [Module.Finite F D] (φ γ : D →ₗ[F] D), φ.comp γ = γ.comp φ → let d₀ : D →ₗ[F] D × D := (φ - LinearMap.id).prod (γ - LinearMap.id); let d₁ : D × D →ₗ[F] D := (γ - LinearMap.id).comp (LinearMap.fst F D D) - (φ - LinearMap.id).comp (LinearMap.snd F D D); (Module.finrank F (LinearMap.ker d₀) : ℤ) - (Module.finrank F (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) : ℤ) + (Module.finrank F (D ⧸ LinearMap.range d₁) : ℤ) = 0) := by sorry

end OMA.S_mo_77170
