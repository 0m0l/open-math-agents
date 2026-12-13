import Mathlib

open scoped BigOperators

namespace OMA.S_mo_156496

/-- The incoherence of a subspace `A ⊆ ℝⁿ`: `max_i ‖P_A e_i‖₂`, where `P_A` is the orthogonal
projection onto `A` and `e_i` is the `i`-th standard basis vector. -/
noncomputable def incoherence {n : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⨆ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖

/-- Relation between the incoherence of a subspace `A ⊆ ℝⁿ` and its dimension `k`
(the rank of a matrix whose row/column space is `A`), and sharpness of the bounds
`√(k/n) ≤ incoherence A ≤ 1`:

* the squared leverages `‖P_A e_i‖²` always sum to the rank: `∑ᵢ ‖P_A e_i‖² = k`;
* hence every `k`-dimensional subspace satisfies `√(k/n) ≤ incoherence A ≤ 1`
  (equivalently `k ≤ n · incoherence(A)²`);
* both bounds are best possible for every `n ≥ 1` and every `k ≤ n` (not only for
  Hadamard orders): some `k`-dimensional subspace has incoherence exactly `√(k/n)`, and,
  when `k ≥ 1`, some `k`-dimensional subspace has incoherence exactly `1`. -/
theorem main :
    ∀ n k : ℕ, 0 < n → k ≤ n →
      (∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k →
          ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) ∧
          Real.sqrt ((k : ℝ) / n) ≤ incoherence A ∧ incoherence A ≤ 1) ∧
      (∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = Real.sqrt ((k : ℝ) / n)) ∧
      (1 ≤ k → ∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = 1) := by
  sorry

end OMA.S_mo_156496
