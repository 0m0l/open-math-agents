import Mathlib

/-!
# Uniform energy comparison for the regularized strain map

Sergio Conti, Matteo Focardi and Flaviana Iurlano,
*A note on the Hausdorff dimension of the singular set of solutions to elasticity type systems*,
Remark 2.2 and equation (2.9).
https://arxiv.org/abs/1804.09945

The norm is the Frobenius norm on real matrices, represented as Euclidean arrays. At zero
regularization the squared norm of V is the p-power of the strain norm. At positive
regularization it controls the regularized energy up to a p-dependent constant and the
p-power of the regularization scale.
-/

namespace OMA.S_arxiv_1804_09945

noncomputable def strainMap {n : ℕ} (p μ : ℝ) (ξ : EuclideanSpace ℝ (Fin n × Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  (μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 4) • ξ

theorem main : ∀ (p : ℝ), 1 < p →
    (∀ (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n × Fin n)),
      ‖strainMap p 0 ξ‖ ^ 2 = ‖ξ‖ ^ p) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (μ : ℝ), 0 < μ →
      ∀ (ξ : EuclideanSpace ℝ (Fin n × Fin n)),
      ‖strainMap p μ ξ‖ ^ 2 ≤ (μ + ‖ξ‖ ^ 2) ^ (p / 2) ∧
      (μ + ‖ξ‖ ^ 2) ^ (p / 2) =
        ‖strainMap p μ ξ‖ ^ 2 + μ * (μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) ∧
      (μ + ‖ξ‖ ^ 2) ^ (p / 2) ≤
        c * ‖strainMap p μ ξ‖ ^ 2 + c * μ ^ (p / 2) := by
  sorry

end OMA.S_arxiv_1804_09945
