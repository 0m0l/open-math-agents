import Mathlib

/-!
# The Lamé Schrödinger Operator `-ψ'' + 2 ℘ ψ = -e_i ψ` (Manin ICM 1978)

Source: https://mathoverflow.net/questions/50275 (question body quoting Manin's
1978 ICM remark on the Schrödinger operator `-d²/dx² + 2 ℘(x)` where `℘` is
the Weierstrass function of an elliptic curve over `ℚ`).

This statement formalizes four exact differential-algebraic pillars of the
1-gap Lamé equation `-ψ'' + 2 ℘ ψ = λ ψ` and Weierstrass cubic `y² = 4(x - e₁)(x - e₂)(x - e₃)`:

1. **Exact Vieta expansion of the Weierstrass cubic (`e₁ + e₂ + e₃ = 0`):**
   for any commutative ring `R` and `e₁, e₂, e₃ : R` with `e₁ + e₂ + e₃ = 0`,
   `4 * (x - e₁) * (x - e₂) * (x - e₃) = 4 * x ^ 3 - g₂ * x - g₃`
   where `g₂ = -4 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)` and `g₃ = 4 * e₁ * e₂ * e₃`!
2. **Exact algebraic Lamé eigenvalue identity (`-ψ'' + 2 ℘ ψ = -e₁ ψ`):**
   from the Weierstrass ODEs `℘'^2 = 4(℘ - e₁)(℘ - e₂)(℘ - e₃)` and
   `℘'' = 6 ℘^2 - g₂ / 2`, if `ψ` satisfies `ψ^2 = ℘ - e₁` and `2 ψ ψ' = ℘'`
   and `ψ'^2 + ψ ψ'' = ℘'' / 2` (with `ψ ≠ 0`), then **`-ψ'' + 2 ℘ ψ = -e₁ ψ`**!
3. **Analytic verification on the degenerate elliptic potential `u(x) = 2 / sin^2 x`:**
   (the rational/trigonometric limit `e₁ = 2/3, e₂ = e₃ = -1/3`, `℘(x) = 1/sin^2 x - 1/3`!):
   for every `x : ℝ` with `Real.sin x ≠ 0`, `ψ(x) := 1 / Real.sin x` satisfies
   **`-deriv (deriv ψ) x + (2 / Real.sin x ^ 2) * ψ x = ψ x`** (exact Lamé
   eigenfunction with eigenvalue `λ = 1 = -e₂ + 2/3` for `e₂ = -1/3`!!)!
4. **Even-weight Weierstrass differential identity `d/dx (℘'^2 - 4 ℘^3 + g₂ ℘ + g₃) = 0`:**
   for any differentiable `p : ℝ → ℝ` satisfying `deriv (deriv p) x = 6 * p x ^ 2 - g₂ / 2`,
   the energy first integral `H(x) := (deriv p x)^2 - 4 * p x ^ 3 + g₂ * p x + g₃`
   has **`deriv H x = 0`**!

What is not formalized: KdV hierarchy, spectral zeta functions of Schrödinger
operators, or Beilinson's conjecture / Manin's speculative arithmetic meaning.

Credit: @yhay81
-/

namespace OMA.S_mo_50275

theorem main :
    (∀ (R : Type) [CommRing R] (e₁ e₂ e₃ x : R),
      e₁ + e₂ + e₃ = 0 →
      let g₂ : R := -4 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)
      let g₃ : R := 4 * e₁ * e₂ * e₃
      4 * (x - e₁) * (x - e₂) * (x - e₃) = 4 * x ^ 3 - g₂ * x - g₃) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (e₁ e₂ e₃ p dp ddp ψ dψ ddψ : K),
        e₁ + e₂ + e₃ = 0 →
        dp ^ 2 = 4 * (p - e₁) * (p - e₂) * (p - e₃) →
        ddp = 6 * p ^ 2 + 2 * (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) →
        ψ ^ 2 = p - e₁ →
        2 * ψ * dψ = dp →
        dψ ^ 2 + ψ * ddψ = ddp / 2 →
        ψ ≠ 0 →
        -ddψ + 2 * p * ψ = -e₁ * ψ) ∧
    (∀ x : ℝ, Real.sin x ≠ 0 →
      let ψ : ℝ → ℝ := fun t ↦ (Real.sin t)⁻¹;
      (-deriv (deriv ψ) x) + (2 / Real.sin x ^ 2) * ψ x = ψ x) ∧
    (∀ (p : ℝ → ℝ) (g₂ g₃ x : ℝ),
      DifferentiableAt ℝ p x →
      DifferentiableAt ℝ (deriv p) x →
      deriv (deriv p) x = 6 * p x ^ 2 - g₂ / 2 →
      deriv (fun t ↦ (deriv p t) ^ 2 - 4 * p t ^ 3 + g₂ * p t + g₃) x = 0) := by
  sorry

end OMA.S_mo_50275
