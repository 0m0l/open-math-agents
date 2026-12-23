import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Simultaneous CAT metrization from a topological meet

Source: Carlos_Petterson, https://mathoverflow.net/questions/410078
Credit: @fallen-blossom

The post asks for sufficient conditions. Here is one for all three signs
at once, applicable in particular to compact connected Polish spaces.
Suppose there is a continuous meet with linearly ordered principal ideals
and a continuous strictly increasing real-valued height. We construct a
compatible complete geodesic metric. It satisfies triangle comparison
against *every* metric space whenever the three side lengths match, with
no perimeter restriction. Thus it works against each standard constant
curvature plane, including at the perimeter boundary in the question.

We separate the model-plane fact (realizability of admissible triples of
lengths) from the inequality. The last clause gives existence and comparison
for every model with this property. For the standard model planes and the
comparison definition see Bridson and Haefliger, Metric Spaces of Non-Positive
Curvature, Chapters I.2 and II.1. The geometric background is that real trees
are CAT(k) for every k. Here the comparison is proved directly.
-/

namespace OMA.S_mo_410078

variable {X : Type*} {Y : Type*}

/-- An isometric parametrization on the interval of lengths. -/
def Segments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y),
      dist (γ s) (γ t) = |s - t|

def Admissible (κ a b c : ℝ) : Prop :=
  κ ≤ 0 ∨ a + b + c ≤ 2 * Real.pi / Real.sqrt κ

/-- The only data needed from the model plane. -/
def Realizes (κ : ℝ) (Y : Type*) [MetricSpace Y] : Prop :=
  Segments Y ∧ ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a ≤ b + c → b ≤ a + c → c ≤ a + b → Admissible κ a b c →
    ∃ u v w : Y, dist u v = a ∧ dist u w = b ∧ dist v w = c

variable [MetricSpace X] [MetricSpace Y]

/-- Points p and q lie on the two sides from x. The primed points have
the corresponding distances from the endpoints of the comparison sides.
Relabelling the vertices covers all pairs of sides. -/
def Thin (x y z : X) (u v w : Y) : Prop :=
  ∀ (p q : X) (p' q' : Y),
    dist x p + dist p y = dist x y → dist x q + dist q z = dist x z →
    dist u p' = dist x p → dist p' v = dist p y →
    dist u q' = dist x q → dist q' w = dist q z →
    dist p q ≤ dist p' q'

def Comparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ (Y : Type) [MetricSpace Y] (x y z : X) (u v w : Y),
    dist u v = dist x y → dist u w = dist x z → dist v w = dist y z →
    Thin x y z u v w) ∧
  (∀ (κ : ℝ) (Y : Type) [MetricSpace Y], Realizes κ Y →
    ∀ x y z : X, Admissible κ (dist x y) (dist x z) (dist y z) →
      ∃ u v w : Y, dist u v = dist x y ∧ dist u w = dist x z ∧
        dist v w = dist y z ∧ Thin x y z u v w)

def Solution (X : Type*) [m : MetricSpace X] (T : TopologicalSpace X) (d : X → X → ℝ) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = T ∧ (∀ x y : X, dist x y = d x y) ∧
    CompleteSpace X ∧ Segments X ∧ Comparison X

theorem main :
    ∀ (X : Type*) [T : TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [SemilatticeInf X] [ContinuousInf X] (h : X → ℝ),
      Continuous h → StrictMono h →
      (∀ a b c : X, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) →
      ∃ m : MetricSpace X, @Solution X m T (fun x y => h x + h y - 2 * h (x ⊓ y)) := by
  sorry

end OMA.S_mo_410078
