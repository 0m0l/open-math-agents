import Mathlib

/-! Source: https://mathoverflow.net/questions/250798 -/

namespace OMA.S_mo_250798

noncomputable def l2Loss {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →ₗ[ℝ] F) (J : E →ₗ[ℝ] G) (b : F) (α : ℝ) (u : E) : ℝ :=
  ‖A u - b‖ ^ 2 + α * ‖J u‖ ^ 2

/-- Replacing the squared L² penalty by an H¹ penalty reduces the derivative norm of the minimizer and bounds the change in the fitted data and signal. -/
theorem main : ∀ (E F G H : Type) [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E →ₗ[ℝ] F) (J : E →ₗ[ℝ] G) (D : E →ₗ[ℝ] H) (b : F) (α : ℝ) (x y : E),
    0 < α →
    (∀ z, l2Loss A J b α x ≤ l2Loss A J b α z) →
    (∀ z, l2Loss A J b α y + α * ‖D y‖ ^ 2 ≤ l2Loss A J b α z + α * ‖D z‖ ^ 2) →
    ‖D y‖ ≤ ‖D x‖ ∧
    ‖A (x - y)‖ ^ 2 + α * ‖J (x - y)‖ ^ 2 ≤
      2 * α * (‖D x‖ ^ 2 - ‖D y‖ ^ 2) := by sorry

end OMA.S_mo_250798
