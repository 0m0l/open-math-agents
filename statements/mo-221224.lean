import Mathlib

/-!
# Variational Energy Minimization and Heat-Trace Convexity in Number Theory

Source: https://mathoverflow.net/questions/221224 (question body on calculus
of variations and PDE methods in analytic number theory; comments `[1]` citing
energy minimization in Arakelov equidistribution, heat-kernel asymptotics in
Yuan's big line bundles, and Conrey's variational calculus for `ζ(s)`).

This statement formalizes four exact variational/analytic pillars directly
from the question and comments `[1]`:

1. **Constrained quadratic energy minimization (exact Cauchy-Schwarz optimum):**
   for any `n : ℕ`, positive weights `w : Fin n → ℝ` (`∀ i, 0 < w i`), and
   `c : Fin n → ℝ` with `∑ i, c i = 1`, let `W := ∑ i, (w i)⁻¹`. When `0 < n`,
   we have **`W⁻¹ ≤ ∑ i, w i * c i ^ 2`**, with equality **iff**
   `∀ i, c i = (w i)⁻¹ / W`!
2. **Euler-Lagrange optimality condition & strict quadratic expansion:**
   for any weights `w : Fin n → ℝ` (`∀ i, 0 < w i`), target `y : Fin n → ℝ`,
   and constraint `S : ℝ`, if `x` satisfies `∀ i, w i * (x i - y i) = lam`
   (constant Lagrange multiplier!), then for every perturbation `h : Fin n → ℝ`
   with `∑ i, h i = 0`:
   `∑ i, w i * (x i + h i - y i) ^ 2 = ∑ i, w i * (x i - y i) ^ 2 + ∑ i, w i * h i ^ 2`,
   hence `x` is the **unique** global minimizer on `{z | ∑ i, z i = ∑ i, x i}`!
3. **Heat-trace positivity, monotonicity, and convexity (`comment [1]`):**
   for any `n : ℕ` (`0 < n`) and eigenvalues `lam : Fin n → ℝ`, the heat trace
   `Z(t) := ∑ i, Real.exp (-t * lam i)` is strictly positive for all `t : ℝ`,
   strictly decreasing when `∀ i, 0 < lam i`, and convex:
   `Z ((t₁ + t₂) / 2) ≤ (Z t₁ + Z t₂) / 2`!
4. **Pythagorean energy orthogonality:**
   if `∑ i, w i * c i * h i = 0`, then
   `∑ i, w i * (c i + h i) ^ 2 = ∑ i, w i * c i ^ 2 + ∑ i, w i * h i ^ 2`.

What is not formalized: Arakelov height equidistribution (Szpiro-Ullmo-Zhang),
Bismut-Vasserot heat-kernel asymptotics, or Conrey's `2/5` zeta theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_221224

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ (w c : Fin n → ℝ),
      (∀ i : Fin n, 0 < w i) → (∑ i : Fin n, c i) = 1 →
      let W : ℝ := ∑ i : Fin n, (w i)⁻¹
      W⁻¹ ≤ ∑ i : Fin n, w i * c i ^ 2 ∧
      (∑ i : Fin n, w i * c i ^ 2 = W⁻¹ ↔ ∀ i : Fin n, c i = (w i)⁻¹ / W)) ∧
    (∀ (n : ℕ) (w x y : Fin n → ℝ) (lam : ℝ),
      (∀ i : Fin n, 0 < w i) →
      (∀ i : Fin n, w i * (x i - y i) = lam) →
      ∀ h : Fin n → ℝ, (∑ i : Fin n, h i) = 0 →
        ∑ i : Fin n, w i * (x i + h i - y i) ^ 2 =
          ∑ i : Fin n, w i * (x i - y i) ^ 2 + ∑ i : Fin n, w i * h i ^ 2 ∧
        (h ≠ 0 → ∑ i : Fin n, w i * (x i - y i) ^ 2 < ∑ i : Fin n, w i * (x i + h i - y i) ^ 2)) ∧
    (∀ (n : ℕ), 0 < n → ∀ (lam : Fin n → ℝ),
      let Z : ℝ → ℝ := fun t ↦ ∑ i : Fin n, Real.exp (-t * lam i)
      (∀ t : ℝ, 0 < Z t) ∧
      ((∀ i : Fin n, 0 < lam i) → ∀ t₁ t₂ : ℝ, t₁ < t₂ → Z t₂ < Z t₁) ∧
      (∀ t₁ t₂ : ℝ, Z ((t₁ + t₂) / 2) ≤ (Z t₁ + Z t₂) / 2)) ∧
    (∀ (n : ℕ) (w c h : Fin n → ℝ),
      ∑ i : Fin n, w i * c i * h i = 0 →
      ∑ i : Fin n, w i * (c i + h i) ^ 2 =
        ∑ i : Fin n, w i * c i ^ 2 + ∑ i : Fin n, w i * h i ^ 2) := by
  sorry

end OMA.S_mo_221224
