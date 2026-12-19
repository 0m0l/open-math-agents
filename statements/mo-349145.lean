import Mathlib

/-!
# Symmetric normalized adjacency matrix versus random-walk matrix
Source: https://mathoverflow.net/questions/349145
The asker compares N_walk = D^{-1} A (rows sum to 1) with N_norm = D^{-1/2} A D^{-1/2}.
For a finite simple graph without isolated vertices we prove the facts that explain why
N_norm is the good normalization: it is symmetric; it has the same characteristic
polynomial as N_walk (they are similar, N_norm = D^{1/2} N_walk D^{-1/2}); the vector
(sqrt d_i) is an eigenvector with eigenvalue 1 (this replaces the row-sum-one property,
which N_norm lacks in general); and every real eigenvalue lies in [-1, 1].
-/

namespace OMA.S_mo_349145

/-- The walk-normalized adjacency matrix `D⁻¹ A`. -/
noncomputable def walkMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => (if G.Adj i j then (1 : ℝ) else 0) / (G.degree i : ℝ)

/-- The symmetric normalized adjacency matrix `D^{-1/2} A D^{-1/2}`. -/
noncomputable def normMat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => (if G.Adj i j then (1 : ℝ) else 0) /
    (Real.sqrt (G.degree i) * Real.sqrt (G.degree j))

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, 0 < G.degree v) →
    (normMat G).IsSymm ∧
    (normMat G).charpoly = (walkMat G).charpoly ∧
    (normMat G).mulVec (fun i => Real.sqrt (G.degree i)) = (fun i => Real.sqrt (G.degree i)) ∧
    (∀ μ : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧ (normMat G).mulVec x = μ • x) → |μ| ≤ 1) := by
  sorry

end OMA.S_mo_349145
