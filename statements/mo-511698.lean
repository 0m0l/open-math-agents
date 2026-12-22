import Mathlib

/-!
# Failure of uniform spectral stability for -Delta + A . nabla under L^infty drifts

Source: https://mathoverflow.net/questions/511698
Credit: @agi2029

Answers MathOverflow 511698 in the negative: even in dimension n = 1 on the bounded
interval Omega = (0, pi) (whose k-th Dirichlet Laplacian eigenvalue is k^2), there is
no uniform spectral stability bound |lambda_k(M(A)) - lambda_k(-Delta)| <= C(R)
depending only on R = ||A||_{L^infty}. For every R > 0 and every C : R, there exist
k >= 1, a bounded piecewise-constant drift A : R -> R with |A(x)| <= R everywhere,
and k pairwise distinct real eigenvalues mu_0, ..., mu_{k-1} in (0, k^2 - C) of
M(A) u = -u'' + A u' on (0, pi) with Dirichlet boundary conditions, each witnessed
by a nonzero C^1([0, pi]), piecewise-C^2 eigenfunction in H^2(0, pi) cap H^1_0(0, pi).
-/

namespace OMA.S_mo_511698

def IsDirichletEigenpair
    (k : ℕ) (A : ℝ → ℝ) (μ : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧
  u Real.pi = 0 ∧
  (∃ x ∈ Set.Ioo 0 Real.pi, u x ≠ 0) ∧
  ∃ u' : ℝ → ℝ,
    ContinuousOn u' (Set.Icc 0 Real.pi) ∧
    (∀ x ∈ Set.Icc 0 Real.pi, HasDerivAt u (u' x) x) ∧
    (∀ r : Fin (2 * k),
      ∀ x ∈ Set.Ioo (((r : ℕ) : ℝ) * Real.pi / (2 * (k : ℝ)))
                    ((((r : ℕ) : ℝ) + 1) * Real.pi / (2 * (k : ℝ))),
        HasDerivAt u' (A x * u' x - μ * u x) x)

theorem main :
    ∀ R : ℝ, 0 < R →
    ∀ C : ℝ,
      ∃ (k : ℕ) (A : ℝ → ℝ) (μ : Fin k → ℝ),
        1 ≤ k ∧
        (∀ x : ℝ, |A x| ≤ R) ∧
        Function.Injective μ ∧
        (∀ j : Fin k, 0 < μ j ∧ μ j < (k : ℝ) ^ 2 - C ∧
          ∃ u : ℝ → ℝ, IsDirichletEigenpair k A (μ j) u) := by
  sorry

end OMA.S_mo_511698
