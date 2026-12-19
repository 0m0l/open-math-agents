import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Self-similar traces of curves rolling inside themselves

Source: https://mathoverflow.net/questions/264144
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

If a smooth simple closed plane curve has a smaller copy that rolls inside it without slipping,
and some interior point of the rolling copy traces a smaller homothetic copy of the original
curve, must the original curve be a circle? We parametrize the boundary by arc length and take
the trace over the entire rolling motion.
-/

namespace OMA.S_mo_264144

open scoped ContDiff

/-- The bounded region inside a simple closed curve, expressed using its complement. -/
def inside (C : Set ℂ) : Set ℂ :=
  {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

/-- A smooth simple closed curve parametrized by arc length with period L. -/
def IsBoundary (c : ℝ → ℂ) (L : ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ ∞ c ∧ Function.Periodic c L ∧
    Set.InjOn c (Set.Ico 0 L) ∧ ∀ r, ‖deriv c r‖ = 1

/-- The placement of a point x at outer arc length r. The inner contact point starts at
the phase b and has traversed the same arc length r on the copy of scale s. -/
noncomputable def placement (c : ℝ → ℂ) (s b : ℝ) (rotation : ℝ → ℂ) (r : ℝ) (x : ℂ) : ℂ :=
  c r + rotation r * (x - (s : ℂ) * c (b + r / s))

/-- The copy stays in the closed region and the unit tangents agree at contact. -/
def RollsInside (c : ℝ → ℂ) (s b : ℝ) (rotation : ℝ → ℂ) : Prop :=
  let C := Set.range c
  let B := Set.range (fun u => (s : ℂ) * c u)
  ∀ r, ‖rotation r‖ = 1 ∧ rotation r * deriv c (b + r / s) = deriv c r ∧
    placement c s b rotation r '' (B ∪ inside B) ⊆ C ∪ inside C

theorem main :
    ∀ (c : ℝ → ℂ) (L s b : ℝ) (rotation : ℝ → ℂ) (p : ℂ),
      IsBoundary c L → 0 < s → s < 1 → RollsInside c s b rotation →
      p ∈ inside (Set.range (fun u => (s : ℂ) * c u)) →
      (∃ (t : ℝ) (a : ℂ), 0 < t ∧ t < 1 ∧
        Set.range (fun r => placement c s b rotation r p) =
          Set.range (fun r => a + (t : ℂ) * c r)) →
      ∃ (center : ℂ) (radius : ℝ), 0 < radius ∧ Set.range c = Metric.sphere center radius := by
  sorry

end OMA.S_mo_264144
