import Mathlib
/-! # Extension of Lipschitz functions preserving the Frobenius norm of the Jacobian
Source: https://mathoverflow.net/questions/375223

We state the proposed extension principle in dimension n = m = 1. In this
dimension the Frobenius norm of the Jacobian is |deriv f x|. A disproof of
this special case disproves the general assertion. The bound formulation
includes the zero essential-supremum case. Functions on an open set are
represented by ambient functions; their values outside the set are irrelevant.
-/
namespace OMA.S_mo_375223
theorem main : ∀ (E : Set ℝ) (f : ℝ → ℝ) (L : NNReal) (C : ℝ),
    IsOpen E → LipschitzOnWith L f E → 0 ≤ C →
    (∀ᵐ x ∂MeasureTheory.volume.restrict E, |deriv f x| ≤ C) →
    ∃ (g : ℝ → ℝ) (K : NNReal), LipschitzWith K g ∧
      Set.EqOn g f E ∧ (∀ᵐ x ∂MeasureTheory.volume, |deriv g x| ≤ C) := by sorry
end OMA.S_mo_375223
