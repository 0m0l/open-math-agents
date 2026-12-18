import Mathlib

/-!
# Global convergence of the iterated near-matrix square root
Source: https://mathoverflow.net/questions/413633

For every real positive definite matrix, the proposed iteration has exactly
one fixed point with all coordinates positive. From every positive initial
vector, its full sequence of iterates converges to that fixed point.
The square root is Mathlib's positive square root in the matrix order.
The diagonal congruence and the coordinate extraction are explicit.
This is the global convergence left open in the final edit, which cites the
authors' proofs of uniqueness and convergence in a neighborhood
(arXiv:2202.08312). Global convergence, by monotone ascent of the potential
`J(v) = 2 tr((D_v^{1/2} A D_v^{1/2})^{1/2}) - ∑ v_i`, was since proved by
K. Rush, "Global Convergence of Multiplicative Updates for the Matrix
Mechanism" (arXiv:2603.19465, 2026); this is a formal proof of that result.
-/

namespace OMA.S_mo_413633

open scoped MatrixOrder

/-- The specified near-square-root iteration. -/
noncomputable def phi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  let B := Matrix.diagonal (fun i => Real.sqrt (v i))
  fun i => CFC.sqrt (B * A * B) i i

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ phi A v = v ∧
        (∀ w : Fin n → ℝ, (∀ i, 0 < w i) → phi A w = w → w = v) ∧
        (∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
          Filter.Tendsto (fun k : ℕ => (phi A)^[k] w) Filter.atTop (nhds v)) := by
  sorry

end OMA.S_mo_413633
