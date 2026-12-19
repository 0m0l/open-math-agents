import Mathlib

/-!
# Gluing along a real analytic manifold
Source: https://mathoverflow.net/questions/96350

Counterexample for degree zero (so forms are real-valued functions): the ambient
real analytic plane is ℂ over ℝ, and the compact analytic curve is its unit circle.
There is a two-open cover with analytic functions restricting to the zero form on
the curve, which are not the restrictions of even a function on any neighborhood.
-/

namespace OMA.S_mo_96350

open Set

theorem main :
    let M := Metric.sphere (0 : ℂ) 1
    IsCompact M ∧ ∃ (U V : Set ℂ) (f g : ℂ → ℝ),
      IsOpen U ∧ IsOpen V ∧ M ⊆ U ∪ V ∧
      AnalyticOnNhd ℝ f U ∧ AnalyticOnNhd ℝ g V ∧
      EqOn f (fun _ => 0) (U ∩ M) ∧ EqOn g (fun _ => 0) (V ∩ M) ∧
      ¬ ∃ (W : Set ℂ) (a : ℂ → ℝ), IsOpen W ∧ M ⊆ W ∧
        EqOn a f (W ∩ U) ∧ EqOn a g (W ∩ V) := by
  sorry

end OMA.S_mo_96350
