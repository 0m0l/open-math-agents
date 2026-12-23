import Mathlib

namespace OMA.S_mo_159493

/-- The 2D Laplacian $\Delta u = \partial_x^2 u + \partial_y^2 u$ on $\mathbb{R}^2$. -/
noncomputable def laplacian (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => deriv (fun x' => u (x', p.2)) x) p.1 +
  deriv (fun y => deriv (fun y' => u (p.1, y')) y) p.2

/-- On a compact rectangle $[0, a] \times [0, b]$ (a manifold with corners), the Dirichlet
Laplacian admits a strictly increasing, unbounded sequence of positive eigenvalues
$\lambda_0 < \lambda_1 < \dots$ with smooth eigenfunctions vanishing on the boundary and
nonvanishing in the interior. -/
theorem main :
    ∀ (a b : ℝ), 0 < a → 0 < b →
    ∃ (lam : ℕ → ℝ) (u : ℕ → ℝ × ℝ → ℝ),
      StrictMono lam ∧
      (∀ M : ℝ, ∃ k : ℕ, M < lam k) ∧
      ∀ k : ℕ,
        0 < lam k ∧
        ContDiff ℝ 2 (u k) ∧
        (∃ x ∈ Set.Ioo (0 : ℝ) a, ∃ y ∈ Set.Ioo (0 : ℝ) b, u k (x, y) ≠ 0) ∧
        (∀ y ∈ Set.Icc (0 : ℝ) b, u k (0, y) = 0 ∧ u k (a, y) = 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) a, u k (x, 0) = 0 ∧ u k (x, b) = 0) ∧
        (∀ p : ℝ × ℝ, -laplacian (u k) p = lam k * u k p) := by
  sorry

end OMA.S_mo_159493
