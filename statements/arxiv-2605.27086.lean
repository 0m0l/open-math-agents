import Mathlib

/-!
# The sharp fixed-volume trace bound

Martin Bauer, Peter W. Michor, and François-Xavier Vialard, *The
Wasserstein–Ebin Metric: A Geometric Lift of Unbalanced Optimal Transport
to the space of Riemannian metrics*, pointwise minimization in the proof of
Theorem 6.2(3), https://arxiv.org/abs/2605.27086.

In a g₁-orthonormal basis, A represents the positive definite endomorphism
g₁⁻¹g₀, with determinant r² for a positive volume ratio r. The trace is
bounded below by d times r to the power 2/d, with equality precisely for
the conformal endomorphism.
-/

namespace OMA.S_arxiv_2605_27086

theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r)
      (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hdet : A.det = r ^ 2),
      (d : ℝ) * r ^ (2 / (d : ℝ)) ≤ A.trace ∧
        (A.trace = (d : ℝ) * r ^ (2 / (d : ℝ)) ↔
          A = r ^ (2 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  sorry

end OMA.S_arxiv_2605_27086
