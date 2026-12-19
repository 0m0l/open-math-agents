import Mathlib
/-! # Initial value problem with heterogeneous initial values
Source: https://mathoverflow.net/questions/349233

The usual existence and uniqueness conclusions do not extend under the usual
regularity assumptions alone: a single smooth globally Lipschitz system with
conditions on different coordinates at different times has nonunique solutions
for homogeneous data and no solution for certain inhomogeneous data.
-/
namespace OMA.S_mo_349233
 theorem main :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.2, -p.1)) ∧
    LipschitzWith 1 (fun p : ℝ × ℝ => (p.2, -p.1)) ∧
    (∃ x₁ y₁ x₂ y₂ : ℝ → ℝ,
      (∀ t, HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt y₁ (-x₁ t) t) ∧
      (∀ t, HasDerivAt x₂ (y₂ t) t ∧ HasDerivAt y₂ (-x₂ t) t) ∧
      x₁ 0 = 0 ∧ y₁ (Real.pi / 2) = 0 ∧
      x₂ 0 = 0 ∧ y₂ (Real.pi / 2) = 0 ∧ y₁ ≠ y₂) ∧
    ¬ ∃ x y : ℝ → ℝ,
      (∀ t, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t) t) ∧
      x 0 = 0 ∧ y (Real.pi / 2) = 1 := by sorry
end OMA.S_mo_349233
