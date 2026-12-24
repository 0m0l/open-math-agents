import Mathlib

/-!
# Functional Equation Sign `-1`: Central Vanishing and Parity of Higher Derivatives

Source: https://mathoverflow.net/questions/71047 (question body noting that
when the functional equation sign of `L(E, s)` is `-1`, the `L`-function
vanishes at the central point!).

This statement formalizes four exact analytic/algebraic pillars directly from
the question:

1. **Forced central vanishing for sign `-1`:**
   over any field `K` with `(2 : K) ≠ 0`, if `f : K → K` satisfies the
   functional equation `f (2 * s₀ - x) = -f x`, then **`f s₀ = 0`**!
2. **Functional equation for all higher derivatives (`iteratedDeriv n`):**
   for any `f : ℝ → ℝ`, `s₀ : ℝ`, `ε : ℝ`, and `n : ℕ`, if
   `∀ x, f (2 * s₀ - x) = ε * f x`, then for ALL `x : ℝ`,
   `iteratedDeriv n f (2 * s₀ - x) = (-1 : ℝ) ^ n * ε * iteratedDeriv n f x`!
3. **Vanishing of all even derivatives for `ε = -1` and odd derivatives for `ε = 1`:**
   - if `∀ x, f (2 * s₀ - x) = -f x`, then `∀ m : ℕ, iteratedDeriv (2 * m) f s₀ = 0`!
   - if `∀ x, f (2 * s₀ - x) = f x`, then `∀ m : ℕ, iteratedDeriv (2 * m + 1) f s₀ = 0`!
4. **Global root-number parity from local signs:**
   for any finite family of local signs `s : Fin n → ℤ` with `s i ∈ {1, -1}`,
   `∏ i, s i = (-1 : ℤ) ^ (Finset.univ.filter (fun i ↦ s i = -1)).card`
   (so `∏ i, s i = -1` iff the number of local `-1` signs is odd!).

What is not formalized: Katz's two-variable `p`-adic `L`-function, Heegner
points, or the Gross-Zagier / Perrin-Riou height formulas.

Credit: @yhay81
-/

namespace OMA.S_mo_71047

theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (f : K → K) (s₀ : K), (∀ x : K, f (2 * s₀ - x) = -f x) → f s₀ = 0) ∧
    (∀ (f : ℝ → ℝ) (s₀ ε : ℝ),
      (∀ x : ℝ, f (2 * s₀ - x) = ε * f x) →
      ∀ (n : ℕ) (x : ℝ),
        iteratedDeriv n f (2 * s₀ - x) = (-1 : ℝ) ^ n * ε * iteratedDeriv n f x) ∧
    (∀ (f : ℝ → ℝ) (s₀ : ℝ),
      ((∀ x : ℝ, f (2 * s₀ - x) = -f x) →
        ∀ m : ℕ, iteratedDeriv (2 * m) f s₀ = 0) ∧
      ((∀ x : ℝ, f (2 * s₀ - x) = f x) →
        ∀ m : ℕ, iteratedDeriv (2 * m + 1) f s₀ = 0)) ∧
    (∀ (n : ℕ) (s : Fin n → ℤ),
      (∀ i : Fin n, s i = 1 ∨ s i = -1) →
      ∏ i : Fin n, s i = (-1 : ℤ) ^ (Finset.univ.filter (fun i ↦ s i = -1)).card) := by
  sorry

end OMA.S_mo_71047
