import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.ProperSpace

open scoped Padic

namespace OMA.S_mo_418260

/-- The posted curve has this model with `a = 2 + 1 / r ^ 2` and horizontal coordinate `u = x - 1`. -/
def model (a : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, a, 0, 1, 0⟩

/-- The 2-adic absolute value of a rational number. -/
noncomputable def normTwo (x : ℚ) : ℝ := ‖(x : ℚ_[2])‖

/-- Positive rank is expressed by the existence of a rational point of infinite order.
The right side parametrizes precisely the nonzero rational parameters of positive rank. -/
theorem main : ∀ r : ℚ, r ≠ 0 →
    ((∃ P : (model (2 + 1 / r ^ 2)).Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0) ↔
      ∃ t q : ℚ, q ^ 2 ≠ 1 ∧
        r = 2 * t * q / ((1 + t ^ 2) * (q ^ 2 - 1)) ∧
        max 1 (normTwo (2 + 1 / r ^ 2)) < normTwo t ^ 2) := by
  sorry

end OMA.S_mo_418260
