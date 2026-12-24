import Mathlib

/-!
# De March's 2^d conjecture on the support of optimal martingale transport

Source: https://arxiv.org/abs/1805.09469
Credit: @SkylerIreland

Let `d ≥ 1` and let `q_1, …, q_d ∈ ℝ[y_1, …, y_d]` be homogeneous quadratic forms whose only common
zero in `ℂ^d` is `0`. Prove or disprove: there exist polynomials `P_1, …, P_d ∈ ℝ[y_1, …, y_d]`,
each of degree at most `1`, such that the system `q_i(y) + P_i(y) = 0` (`1 ≤ i ≤ d`) has exactly
`2^d` distinct real solutions `y ∈ ℝ^d`, at each of which the gradients of the `q_i + P_i` are
linearly independent. This is the algebraic form of a question in martingale optimal transport:
whether the conditional law of an optimal two-marginal martingale coupling can charge `2^d` points.

The `d` gradients at `y` are linearly independent exactly when the Jacobian matrix
`(∂ⱼ (q_i + P_i)(y))` has nonzero determinant.
-/

namespace OMA.S_finance_martingale_transport_support

open MvPolynomial

/-- The real solutions of the system `F i = 0` for all `i`. -/
def solutions {d : ℕ} (F : Fin d → MvPolynomial (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ i, eval y (F i) = 0}

/-- The gradients of the `F i` at `y` are linearly independent. -/
def IsNondegenerate {d : ℕ} (F : Fin d → MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) : Prop :=
  (Matrix.of fun i j => eval y (pderiv j (F i))).det ≠ 0

theorem main : ∀ d : ℕ, 1 ≤ d → ∀ q : Fin d → MvPolynomial (Fin d) ℝ,
    (∀ i, (q i).IsHomogeneous 2) → (∀ z : Fin d → ℂ, (∀ i, aeval z (q i) = 0) → z = 0) →
      ∃ P : Fin d → MvPolynomial (Fin d) ℝ, (∀ i, (P i).totalDegree ≤ 1) ∧
        (solutions fun i => q i + P i).encard = 2 ^ d ∧
          ∀ y ∈ solutions (fun i => q i + P i), IsNondegenerate (fun i => q i + P i) y := by
  sorry

end OMA.S_finance_martingale_transport_support
