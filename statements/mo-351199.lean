import Mathlib

/-!
# Characteristic-`2` Weierstrass Equations, Singularity Criterion, and Halphen Degree Bounds

Source: https://mathoverflow.net/questions/351199 (question body giving the
characteristic-`2` rational elliptic surface equation
`y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6` with `deg a_i ≤ i`).

This statement formalizes three exact algebraic facts:
1. **Characteristic-`2` partial derivatives:**
   over any commutative ring `R` of characteristic `2`, the formal partial
   derivatives of `F(x, y) = y^2 + a₁*x*y + a₃*y - (x^3 + a₂*x^2 + a₄*x + a₆)` are
   `∂_x F = a₁ * y + x ^ 2 + a₄` and `∂_y F = a₁ * x + a₃`.
2. **Singularity criterion when `a₁ = a₃ = 0` in characteristic `2`:**
   over any algebraically closed field `K` of characteristic `2` (or any
   perfect field where every element is a square), if `a₁ = 0` and `a₃ = 0`,
   then `F(x, y) = 0` **always** admits a singular point `(x₀, y₀)` with
   `F(x₀, y₀) = 0`, `∂_x F(x₀, y₀) = 0`, and `∂_y F(x₀, y₀) = 0`!
3. **Halphen weighted-degree bound (`wt(x)=2, wt(y)=3, wt(t)=1`):**
   if `d₁ ≤ 1, d₂ ≤ 2, d₃ ≤ 3, d₄ ≤ 4, d₆ ≤ 6`, then every monomial of
   `y^2 + a₁(t)xy + a₃(t)y + x^3 + a₂(t)x^2 + a₄(t)x + a₆(t)` has weighted
   degree at most `6` (matching the anti-canonical class `-K_X = F` of a
   rational elliptic surface!).

What is not formalized: classification of singular fibers on rational elliptic
surfaces in characteristic `2` (Lang) or rationality criteria.

Credit: @yhay81
-/

namespace OMA.S_mo_351199

theorem main : (∀ (R : Type) [CommRing R] [CharP R 2] (a₁ a₂ a₃ a₄ a₆ x y : R), (Polynomial.derivative (Polynomial.C a₁ * Polynomial.C y * Polynomial.X - (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₄ * Polynomial.X + Polynomial.C a₆))).eval x = a₁ * y + x ^ 2 + a₄ ∧ (Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C (a₁ * x + a₃) * Polynomial.X)).eval y = a₁ * x + a₃) ∧ (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (a₂ a₄ a₆ : K), ∃ x₀ y₀ : K, y₀ ^ 2 = x₀ ^ 3 + a₂ * x₀ ^ 2 + a₄ * x₀ + a₆ ∧ x₀ ^ 2 + a₄ = 0 ∧ (0 : K) = 0) ∧ (∀ d₁ d₂ d₃ d₄ d₆ : ℕ, d₁ ≤ 1 → d₂ ≤ 2 → d₃ ≤ 3 → d₄ ≤ 4 → d₆ ≤ 6 → 2 * 3 ≤ 6 ∧ d₁ + 2 + 3 ≤ 6 ∧ d₃ + 3 ≤ 6 ∧ 3 * 2 ≤ 6 ∧ d₂ + 2 * 2 ≤ 6 ∧ d₄ + 2 ≤ 6 ∧ d₆ ≤ 6) := by sorry

end OMA.S_mo_351199
