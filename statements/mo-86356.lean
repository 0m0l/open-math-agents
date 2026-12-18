import Mathlib

/-!
# Expected operator norm of inverse Wishart matrix

Source: https://mathoverflow.net/questions/86356
Credit: @bry789123-star

The post notes that the expectation of `‖W⁻¹‖_op` is finite because the operator norm of `W⁻¹`
is bounded above by `trace(W⁻¹)`, where `W` is a (white) Wishart matrix assumed to be invertible
(hence positive definite). Stated here: for every real positive definite `p × p` matrix `W`, the
operator norm of `W⁻¹` (as a linear map on Euclidean space `ℝ^p`, i.e. the standard `‖·‖_op`)
is at most `trace(W⁻¹)`. This is class C: the post's actual question (an `O(1/n)` bound on
`E ‖W⁻¹‖_op` as `n, p → ∞`) is not what is stated here.
-/

namespace OMA.S_mo_86356

theorem main : ∀ (p : ℕ) (W : Matrix (Fin p) (Fin p) ℝ), W.PosDef →
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖ ≤ W⁻¹.trace := by
  sorry

end OMA.S_mo_86356
