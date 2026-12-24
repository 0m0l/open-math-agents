import Mathlib

namespace OMA.S_mo_86996

theorem main :
    (∀ (f g : ℝ → ℝ) (x : ℝ), Filter.EventuallyEq (nhds x) f g → deriv f x = deriv g x) ∧
    (∃ f g : ℝ → ℝ,
      Differentiable ℝ f ∧ Differentiable ℝ g ∧
      Filter.EventuallyEq (nhds (0 : ℝ)) f g ∧
      (∫ t in (-1 : ℝ)..(1 : ℝ), deriv f t) ≠ (∫ t in (-1 : ℝ)..(1 : ℝ), deriv g t)) := by
  sorry

end OMA.S_mo_86996
