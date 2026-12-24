import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Boundary-to-boundary geodesics
Source: https://mathoverflow.net/questions/324256
Following the recurrence and punctured sphere suggestions at https://mathoverflow.net/a/434526.

(a) Assume, as clarified in the comments, connectedness and a nonempty
boundary. A closed component would otherwise be an immediate exception.
Extend the metric across the boundary to a closed manifold. Use measurable
orthonormal frames to write Liouville measure as volume times sphere
measure. T is the time-one map and out records being strictly outside.
The geometric inputs are Liouville invariance, the flow law, measurability
of a past visit in a bounded interval (an open condition in the bundle),
and the following two facts.

* At every interior point a shortest segment to the boundary arrives
  normally. Continuing a little gives an exterior point, hence an open
  set of directions with a past visit.
* Almost every vector is clear of all tangencies. The tangent unit
  bundle of the boundary, swept out for countably many compact time
  intervals, has dimension at most 2d-2 in dimension 2d-1.

Two exterior visits on opposite sides of a clear interior vector
give the desired segment by taking the first boundary hits on each side.

(b) Take the unit sphere with the cap z > c removed, 0 < c < 1.
The band |z| < c is open of positive area. Every point in it is regular
by a meridian. On *any* unit great circle through the point the height
is a cos t + b sin t, a = z. We prove that any boundary times bracketing
zero strictly enclose at least one of the conjugate times ±π (the
normal Jacobi field has scalar coefficient sin t). Thus the entire
band consists of non-optimal regular points.
-/

open MeasureTheory Filter Real
namespace OMA.S_mo_324256

def Past {X : Type} (out : X → ℝ → Prop) (k : ℕ) : Set X :=
  {x | ∃ t : ℝ, -(k : ℝ) ≤ t ∧ t < 0 ∧ out x t}

theorem main :
    (∀ {M D : Type} [MeasurableSpace M] [MeasurableSpace D]
      (μ : Measure M) (ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (T : M × D → M × D) (out : M × D → ℝ → Prop)
      (inside : M → Prop) (clear : M × D → Prop),
      MeasurePreserving T (μ.prod ν) (μ.prod ν) →
      (∀ x (n : ℕ) t, out (T^[n] x) t → out x (n + t)) →
      (∀ k, MeasurableSet (Past out k)) →
      (∀ p, inside p → ν {v | ∃ k, (p,v) ∈ Past out k} ≠ 0) →
      (∀ᵐ x ∂μ.prod ν, clear x) →
      ∀ᵐ p ∂μ, inside p → ∃ v, clear (p,v) ∧
        (∃ t < (0 : ℝ), out (p,v) t) ∧ (∃ t > (0 : ℝ), out (p,v) t)) ∧
    ∀ a b c l r : ℝ, |a| < c → l < 0 → 0 < r →
      a * cos l + b * sin l = c → a * cos r + b * sin r = c →
      l < -π ∨ π < r := by
  sorry

end OMA.S_mo_324256
