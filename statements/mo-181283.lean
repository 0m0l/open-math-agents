import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace OMA.S_mo_181283

noncomputable def T (a b c d x y : ℝ) : ℝ :=
  (a * Real.cos y + b * Real.sin y) * Real.cos x +
  (c * Real.cos y + d * Real.sin y) * Real.sin x

noncomputable def Tx (a b c d x y : ℝ) : ℝ :=
  -(a * Real.cos y + b * Real.sin y) * Real.sin x +
  (c * Real.cos y + d * Real.sin y) * Real.cos x

theorem main :
    ∀ (a b c d x y : ℝ), a * d - b * c ≠ 0 →
      ¬ (T a b c d x y = 0 ∧ Tx a b c d x y = 0) := by
  sorry

end OMA.S_mo_181283
