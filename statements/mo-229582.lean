import Mathlib

/-!
# Solvability, energy minimization, and uniqueness of the Dirichlet-to-Neumann transmission system

Source: https://mathoverflow.net/q/229582 (answers, scores 1 and 0).

The score-1 answer reduces a double-layer jump problem across a separating hypersurface
`S` dividing a manifold into `D₁` and `D₂` to the Dirichlet-to-Neumann operators `N₁, N₂`
and their sum `N = N₁ + N₂`: these are self-adjoint positive-semidefinite operators
sharing the common kernel `K` (the constants), and solving the transmission system
`g₁ - g₂ = g`, `N₁ g₁ + N₂ g₂ = 0` reduces to solving `N g₂ = -N₁ g`.
The comments on the answers also note the compatibility condition for solving
`Δ G = δ_y - 1/vol(M)` on a compact manifold (right-hand side orthogonal to the constants `K`).

For any finite-dimensional real inner product space `H`, any two symmetric
positive-semidefinite linear maps `N₁, N₂ : H →ₗ[ℝ] H`, and any subspace `K : Submodule ℝ H`
with `LinearMap.ker N₁ = K` and `LinearMap.ker N₂ = K`, letting `N := N₁ + N₂`, we state:
1. `N` is symmetric, positive-semidefinite, and satisfies `LinearMap.ker N = K`.
2. Fredholm compatibility: for any `f : H`, `f ∈ LinearMap.range N ↔ f ∈ Kᗮ`.
3. For every `g : H`, `-N₁ g ∈ Kᗮ`, so there exist `g₁, g₂ : H` solving the transmission
   system `g₁ - g₂ = g ∧ N₁ g₁ + N₂ g₂ = 0` (equivalently `N g₂ = -N₁ g` and `g₁ = g₂ + g`).
4. Uniqueness modulo `K`: any two solutions `(g₁, g₂)` and `(g₁', g₂')` satisfy
   `g₁' - g₁ ∈ K ∧ g₂' - g₂ = g₁' - g₁`.
5. Variational characterization: a pair `(g₁, g₂)` with `g₁ - g₂ = g` solves
   `N₁ g₁ + N₂ g₂ = 0` if and only if it globally minimizes the Dirichlet energy
   `u₁ ↦ ⟪u₁, N₁ u₁⟫_ℝ + ⟪u₂, N₂ u₂⟫_ℝ` over all pairs `(u₁, u₂)` with `u₁ - u₂ = g`.

What is not stated: infinite-dimensional pseudodifferential operator theory, `H^s(S)`
to `H^{s+1/2}(Dᵢ)` Sobolev regularity, smooth elliptic regularity, or existence of
harmonic extensions on Riemannian manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_229582

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (N₁ N₂ : H →ₗ[ℝ] H) (K : Submodule ℝ H),
      N₁.IsSymmetric →
      N₂.IsSymmetric →
      (∀ x : H, 0 ≤ @inner ℝ H _ x (N₁ x)) →
      (∀ x : H, 0 ≤ @inner ℝ H _ x (N₂ x)) →
      LinearMap.ker N₁ = K →
      LinearMap.ker N₂ = K →
      let N : H →ₗ[ℝ] H := N₁ + N₂
      N.IsSymmetric ∧
      (∀ x : H, 0 ≤ @inner ℝ H _ x (N x)) ∧
      LinearMap.ker N = K ∧
      (∀ f : H, f ∈ LinearMap.range N ↔ f ∈ Kᗮ) ∧
      (∀ g : H,
        -N₁ g ∈ Kᗮ ∧
        (∃ g₁ g₂ : H, g₁ - g₂ = g ∧ N₁ g₁ + N₂ g₂ = 0 ∧ N g₂ = -N₁ g) ∧
        (∀ g₁ g₂ g₁' g₂' : H,
          g₁ - g₂ = g → N₁ g₁ + N₂ g₂ = 0 →
          g₁' - g₂' = g → N₁ g₁' + N₂ g₂' = 0 →
          g₁' - g₁ ∈ K ∧ g₂' - g₂ = g₁' - g₁) ∧
        (∀ g₁ g₂ : H, g₁ - g₂ = g →
          (N₁ g₁ + N₂ g₂ = 0 ↔
            ∀ u₁ u₂ : H, u₁ - u₂ = g →
              @inner ℝ H _ g₁ (N₁ g₁) + @inner ℝ H _ g₂ (N₂ g₂) ≤
                @inner ℝ H _ u₁ (N₁ u₁) + @inner ℝ H _ u₂ (N₂ u₂)))) := by
  sorry

end OMA.S_mo_229582
