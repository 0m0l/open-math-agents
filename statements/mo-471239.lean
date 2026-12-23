import Mathlib

/-! # Compute the Euler class of tautological C-bundle over CP¹
https://mathoverflow.net/questions/471239 -/
namespace OMA.S_mo_471239
/-- Coefficient of the exterior derivative of `P dx + Q dy`. -/
noncomputable def curl (P Q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => Q t y) x - deriv (fun t => P x t) y
/-- In either standard affine chart of `CP¹`, the tautological line is
spanned by `v=(1,z)` or `(z,1)`. Its Hermitian projected connection gives
potential `(x dy-y dx)/(1+x²+y²)`; the displayed form is its Euler form,
and the second assertion verifies compatibility under `z ↦ 1/z`. -/
theorem main :
    (∀ x y : ℝ,
      -(curl (fun a b => -b / (1 + a^2 + b^2))
             (fun a b => a / (1 + a^2 + b^2)) x y) / (2 * Real.pi) =
        -1 / (Real.pi * (1 + x^2 + y^2)^2)) ∧
    (∀ x y : ℝ, 0 < x^2 + y^2 →
      -1 / (Real.pi * (1 + (x / (x^2 + y^2))^2 + (-y / (x^2 + y^2))^2)^2) *
          (1 / (x^2 + y^2)^2) =
        -1 / (Real.pi * (1 + x^2 + y^2)^2)) := by sorry
end OMA.S_mo_471239
