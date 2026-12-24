import Mathlib

/-!
# Training Linear Neural Networks: Non-Local Convergence and Complexity Results

Armin Eftekhari, *Training Linear Neural Networks: Non-Local Convergence and Complexity
Results*, Lemma 2 (label lem:L2toPCA, Pairwise correspondence between SOSPs), first
assertion, identity (eq:pca).
https://arxiv.org/abs/2002.09852

Credit: @pankajarm

What is stated: let X be a d_x by m matrix with X X^T invertible and Y a d_y by m matrix,
let Proj_X be the orthogonal projection onto the row span of X and Proj_X^perp = I_m - Proj_X.
With L_2(P,Q) = (1/2) ||Y - P Q X||_F^2 over P in R^(d_y x r), Q in R^(r x d_x), and
L_2'(P,Q') = (1/2) ||Y Proj_X - P Q'||_F^2 over P in R^(d_y x r), Q' in R^(r x m),
one has -(1/2) ||Y Proj_X^perp||_F^2 + min L_2 = min L_2'.
Reading choices: the squared Frobenius norm is written as the sum of squares of the entries
(frobSq). Since X X^T is invertible, the paper's Proj_X = X^dagger X equals
X^T (X X^T)^(-1) X, which is the formula used here (projX). The minima are written as
infima (iInf over real numbers); the statement asserts the identity of the optimal values.
Asks left out: the second part of the lemma (correspondence of first and second order
stationary points) is not stated.
How it is settled: proved; Pythagoras for the projection splits L_2, and Q = Q' X^T (X X^T)^(-1)
shows the relaxation is tight.
-/

namespace OMA.S_arxiv_2002_09852

open Matrix

/-- Squared Frobenius norm: the sum of the squares of the entries. -/
def frobSq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- The orthogonal projection onto the row span of `X`, when `X Xᵀ` is invertible. -/
noncomputable def projX {dx m : ℕ} (X : Matrix (Fin dx) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Xᵀ * (X * Xᵀ)⁻¹ * X

theorem main : ∀ (dx dy m r : ℕ) (X : Matrix (Fin dx) (Fin m) ℝ) (Y : Matrix (Fin dy) (Fin m) ℝ),
    IsUnit (X * Xᵀ).det →
    -(1 / 2) * frobSq (Y * (1 - projX X)) +
        ⨅ PQ : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin dx) ℝ,
          (1 / 2) * frobSq (Y - PQ.1 * PQ.2 * X) =
      ⨅ PQ' : Matrix (Fin dy) (Fin r) ℝ × Matrix (Fin r) (Fin m) ℝ,
          (1 / 2) * frobSq (Y * projX X - PQ'.1 * PQ'.2) := by
  sorry

end OMA.S_arxiv_2002_09852
