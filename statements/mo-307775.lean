import Mathlib
/-! # Must bounded, closed, smooth curves with long straights have sharp bends?
https://mathoverflow.net/questions/307775
We formalize the question's stated ``large Jacobian'' proxy for a straight:
a curve has a long high-speed segment if its speed is large throughout [0,1].
The result below disproves the proposed implication for that proxy. -/
namespace OMA.S_mo_307775
noncomputable def speed (x y : ℝ → ℝ) (t : ℝ) := Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2)
noncomputable def curvature (x y : ℝ → ℝ) (t : ℝ) := |deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t| / speed x y t ^ 3
/-- Repeatedly traversing a circle gives an arbitrarily long (in the
large-Jacobian sense) high-speed segment, while its curvature stays two. -/
theorem main : ∀ M : ℝ, ∃ x y : ℝ → ℝ,
  (∀ k : ℕ, ContDiff ℝ k x) ∧ (∀ k : ℕ, ContDiff ℝ k y) ∧
  Function.Periodic x 1 ∧ Function.Periodic y 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Icc 0 1 ∧ y t ∈ Set.Icc 0 1 ∧ M < speed x y t) ∧
  (∀ t : ℝ, curvature x y t = 2) := by sorry
end OMA.S_mo_307775
