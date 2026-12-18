import Mathlib

/-! # Lagrange-Newton minimization and initial value for the Lagrange multipliers
Source: https://mathoverflow.net/questions/293360

Projection-based multiplier initialization minimizes the squared Euclidean KKT residual at a fixed primal point.
-/
namespace OMA.S_mo_293360

theorem main :
    ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
      (f : E → ℝ) (h : E → F) (x : E), ContDiff ℝ 2 f → ContDiff ℝ 2 h →
      let B := (fderiv ℝ h x).adjoint
      let K := LinearMap.range B.toLinearMap
      ∃ μ : F, B μ = K.starProjection (-gradient f x) ∧ ∀ ν : F,
        ‖gradient f x + B μ‖ ^ 2 + ‖h x‖ ^ 2 ≤
          ‖gradient f x + B ν‖ ^ 2 + ‖h x‖ ^ 2 := by
  sorry

end OMA.S_mo_293360
