import Mathlib

/-!
# Limits of regularized solutions of a singular ODE

Source: https://mathoverflow.net/questions/287195
Credit: @kent234535

The post gives a three-variable regularized system. In the author's follow-up,
the proposed real-valued convergence is explicitly restricted to positive
initial x. This statement answers that convergence question by a counterexample
with c = d = 0 and initial data (1, 1, 0). The family is global on t ≥ 0 for
each positive regularization parameter. Its y coordinate diverges at every
positive time.
-/

namespace OMA.S_mo_287195

open Filter
open scoped Topology

/-- A global forward solution to the three equations from the post. -/
def Solves (c d ε : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivAt x (c - (x t)^2 / (t + ε)^2) t ∧
    HasDerivAt y (x t * y t / (t + ε)^2) t ∧
    HasDerivAt z (d - (y t)^2 / (t + ε)^2) t

theorem main :
    ∃ x y z : ℝ → ℝ → ℝ,
      (∀ ε > 0, x ε 0 = 1 ∧ y ε 0 = 1 ∧ z ε 0 = 0 ∧ Solves 0 0 ε (x ε) (y ε) (z ε)) ∧
      ∀ t > 0, Tendsto (fun ε => y ε t) (𝓝[>] (0 : ℝ)) atTop := by
  sorry

end OMA.S_mo_287195
