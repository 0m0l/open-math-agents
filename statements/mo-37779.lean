import Mathlib

namespace OMA.S_mo_37779

/-- A multivariable function `G : (Fin n → ℝ) → ℝ` is separable if it factors as a product of
single-variable functions `∏ i, f i (w i)`. -/
def IsSeparable {n : ℕ} (G : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ f : Fin n → ℝ → ℝ, ∀ w : Fin n → ℝ, G w = ∏ i : Fin n, f i (w i)

/-- Every real quadratic exponential `x ↦ exp (x ⬝ᵥ (A *ᵥ x))` with symmetric matrix `A`
can be made separable by an orthogonal linear change of variables `w ↦ U *ᵥ w`
(which has unit Jacobian `|det U| = 1`). -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.IsHermitian →
      ∃ U : Matrix (Fin n) (Fin n) ℝ,
        U * U.transpose = 1 ∧ U.transpose * U = 1 ∧ |U.det| = 1 ∧
        IsSeparable (fun w => Real.exp (dotProduct (U.mulVec w) (A.mulVec (U.mulVec w)))) := by
  sorry

end OMA.S_mo_37779
