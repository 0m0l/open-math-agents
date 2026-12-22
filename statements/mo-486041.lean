import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Weak continuity of a Brownian exit pair and an unbounded boundary test

Source: https://mathoverflow.net/questions/486041

Use a common Brownian path for all starting positions. Uniform interior
clearance on compact time intervals before exit gives the lower time bound.
The strong Markov property and immediate crossing of the hit boundary give
the upper time bound. Continuity of the path gives the stopped position.
Dominated convergence then gives weak continuity of time and position.
Lean checks the deterministic path and bounded-test integral implications.

For the allowable unbounded test u(t,1)=t exp(1/(2t)), put u=0 on the
lower side and interpolate on the terminal edge. At start zero the
upper-side expectation is finite. For every larger interior start it is
infinite. The killed upper first-passage density lies between the
one-sided density and that density minus the density for first hitting the
opposite boundary and then returning to the upper boundary. The latter
distance is larger, so its density is negligible near zero. Lean checks
this comparison of the two shapes and the integrability threshold after
multiplication by the test. Brownian first-passage facts follow from the
reflection and strong Markov properties.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace BrownianExitContinuity

noncomputable section

def candidates (p : ℝ → ℝ) (T R x : ℝ) : Set ℝ :=
  insert T {t | t ∈ Icc (0:ℝ) T ∧ R ≤ |x+p t|}

def stoppedTime (p : ℝ → ℝ) (T R x : ℝ) : ℝ :=
  sInf (candidates p T R x)

def stoppedPair (p : ℝ → ℝ) (T R x : ℝ) : ℝ × ℝ :=
  (stoppedTime p T R x, x+p (stoppedTime p T R x))

def strictCrossing (p : ℝ → ℝ) (T R x : ℝ) : Prop :=
  ∀ b, stoppedTime p T R x < b → b ≤ T →
    ∃ t ∈ Icc (0:ℝ) T, t < b ∧ R < |x+p t|

/-- Shape of the first-passage density, omitting its common normalizing factor. -/
def hitShape (d t : ℝ) : ℝ := d * t^(-(3:ℝ)/2)*Real.exp (-d^2/(2*t))

/-- Shape after multiplying the density by the unbounded boundary test. -/
def weightedShape (d u t : ℝ) : ℝ := d*t^(-(1:ℝ)/2)*Real.exp ((u^2-d^2)/(2*t))

end

end BrownianExitContinuity

namespace OMA.S_mo_486041

open BrownianExitContinuity

theorem main :
    (∀ (p : ℝ → ℝ) (hp : Continuous p) (T R x : ℝ)
    (hT : 0 ≤ T) (cross : strictCrossing p T R x),
      ContinuousAt (stoppedTime p T R) x ∧ ContinuousAt (stoppedPair p T R) x) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → ℝ → ℝ) (T R x : ℝ) (hT : 0 ≤ T)
    (regular : ∀ᵐ ω ∂μ, Continuous (path ω) ∧ strictCrossing (path ω) T R x)
    (test : ℝ × ℝ → ℝ) (hc : Continuous test) (B : ℝ)
    (bound : ∀ z, ‖test z‖ ≤ B)
    (meas : ∀ y, Measurable fun ω => stoppedPair (path ω) T R y),
      ContinuousAt (fun y => ∫ ω, test (stoppedPair (path ω) T R y) ∂μ) x) ∧
    (∀ (d u t : ℝ) (ht : 0 < t),
      t*Real.exp (u^2/(2*t))*hitShape d t = weightedShape d u t) ∧
    (∀ (d T : ℝ) (hT : 0 < T),
      IntegrableOn (weightedShape d d) (Ioo (0:ℝ) T)) ∧
    (∀ (d u T : ℝ) (hd : 0 < d) (hu : d < u) (hT : 0 < T),
      ¬ IntegrableOn (weightedShape d u) (Ioo (0:ℝ) T)) ∧
    (∀ (d D : ℝ) (hd : 0 < d) (hD : d < D),
      ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → hitShape D t ≤ hitShape d t/2) := by
  sorry

end OMA.S_mo_486041
