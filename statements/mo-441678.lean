import Mathlib

/-!
# Base-Change Euler Factor Factorization and Cyclic Character Orthogonality

Source: https://mathoverflow.net/questions/441678 (question body and comments
noting that for abelian extensions `K / Q`, the base-changed L-function `L(E/K, s)`
factors as a product of Dirichlet-character twists `L(E, chi, s)`).

This statement formalizes three exact algebraic identities behind abelian base change:
1. **Quadratic base-change Euler factor identity:**
   for any `α, β, t : ℂ` and any quadratic character value `χ ∈ {1, -1, 0}`:
   - Split (`χ = 1`): `((1 - α*t)*(1 - β*t)) * ((1 - α*χ*t)*(1 - β*χ*t)) = ((1 - α*t)*(1 - β*t))^2`.
   - Inert (`χ = -1`): `((1 - α*t)*(1 - β*t)) * ((1 - α*χ*t)*(1 - β*χ*t)) = (1 - α^2*t^2)*(1 - β^2*t^2)`.
   - Ramified (`χ = 0`): `((1 - α*t)*(1 - β*t)) * ((1 - α*χ*t)*(1 - β*χ*t)) = (1 - α*t)*(1 - β*t)`.
2. **General cyclic inertia-degree factorization over `ℂ`:**
   for every `f : ℕ` with `0 < f` and every `u : ℂ`,
   `∏ j ∈ Finset.range f, (1 - Complex.exp (2 * Real.pi * Complex.I * j / f) * u) = 1 - u ^ f`.
3. **Finite cyclic character orthogonality:**
   for every `n : ℕ` with `0 < n` and every `k : ℕ`,
   `∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * j * k / n) = if n ∣ k then n else 0`.

What is not formalized: modularity of elliptic curves, automorphic base change for
solvable extensions, or Brauer induction.

Credit: @yhay81
-/

namespace OMA.S_mo_441678

theorem main : (∀ (α β t : ℂ), (((1 - α * t) * (1 - β * t)) * ((1 - α * 1 * t) * (1 - β * 1 * t)) = ((1 - α * t) * (1 - β * t)) ^ 2) ∧ (((1 - α * t) * (1 - β * t)) * ((1 - α * (-1) * t) * (1 - β * (-1) * t)) = (1 - α ^ 2 * t ^ 2) * (1 - β ^ 2 * t ^ 2)) ∧ (((1 - α * t) * (1 - β * t)) * ((1 - α * 0 * t) * (1 - β * 0 * t)) = (1 - α * t) * (1 - β * t))) ∧ (∀ (f : ℕ), 0 < f → ∀ (u : ℂ), ∏ j ∈ Finset.range f, (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * u) = 1 - u ^ f) ∧ (∀ (n : ℕ), 0 < n → ∀ (k : ℕ), ∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) = if n ∣ k then (n : ℂ) else 0) := by sorry

end OMA.S_mo_441678
