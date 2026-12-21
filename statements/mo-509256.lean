import Mathlib

namespace OMA.S_mo_509256

theorem main :
    ∀ (R : ℝ), 0 < R →
      ∃ u : ℝ → ℝ,
        (∀ y : ℝ, u (y + Real.pi * R) = -u y) ∧
        (∃ y : ℝ, u y ≠ 0) ∧
        (∀ y : ℝ, Real.cos (y / R) ≠ 0 →
          deriv (deriv u) y - (1 / R) * Real.tan (y / R) * deriv u y =
            -(2 / R ^ 2) * u y) := by
  sorry

end OMA.S_mo_509256
