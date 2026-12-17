import Mathlib

/-!
# Every symmetric matrix is a Coulomb-like matrix (off the diagonal)
Source: https://mathoverflow.net/questions/481509
The asker defines w_ij = (mu_i . mu_j) / ||x_i - x_j||^2 and asks when a general symmetric matrix W can be
written this way for suitable mass vectors mu_i and positions x_i. The diagonal is not defined by the formula
(the positions of distinct neurons are distinct, and i = j would divide by zero), so the requirement is on the
off-diagonal entries i != j.
Claim: for every n and every symmetric real n x n matrix W there are mass vectors mu_i in R^n and pairwise
distinct positions x_i (here even on a line, in R^1) with w_ij = (mu_i . mu_j) / ||x_i - x_j||^2 for all i != j.
So no condition on W is needed beyond symmetry (and the dimension of the mass vectors n suffices).
-/

namespace OMA.S_mo_481509

theorem main : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ), W.IsSymm →
    ∃ (μ : Fin n → EuclideanSpace ℝ (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin 1)),
      Function.Injective x ∧
      ∀ i j : Fin n, i ≠ j → W i j = inner ℝ (μ i) (μ j) / ‖x i - x j‖ ^ 2 := by
  sorry

end OMA.S_mo_481509
