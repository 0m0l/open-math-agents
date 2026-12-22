import Mathlib

/-!
# Stretched eigenvectors: a Perron-Frobenius theorem for 0 < alpha < 1
Source: https://mathoverflow.net/questions/300559
The asker studies solutions of lambda * v = A v^alpha with the normalization sum v = 1, for a matrix A
with positive entries, and asks whether Perron-Frobenius type statements (existence and uniqueness of a
nonnegative solution) generalize from alpha = 1 to alpha different from 1.
Claim: for every n >= 1, every n x n matrix A with all entries positive and every 0 < alpha < 1, there is
exactly one pair (lambda, v) with v nonnegative, sum v = 1 and lambda * v_i = sum_j A_ij * v_j ^ alpha.
(Entrywise power is the real power.) So uniqueness persists for alpha < 1.
-/

namespace OMA.S_mo_300559

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 < A i j) →
    ∀ α : ℝ, 0 < α → α < 1 →
    ∃! p : ℝ × (Fin n → ℝ), (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧
      ∀ i, p.1 * p.2 i = ∑ j, A i j * (p.2 j) ^ α := by
  sorry

end OMA.S_mo_300559
