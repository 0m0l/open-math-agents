import Mathlib

/-!
# The Hausdorff distance between shapes

Source: https://mathoverflow.net/questions/41501
Credit: @vince-gonzalez

The post asks about morphing between two topologically equivalent shapes in three-space along a
shortest path, which presupposes a notion of distance between shapes to be shortest with respect to.

Formalized here are the properties that make the Hausdorff distance such a notion on the subsets of
a metric space: it is non-negative, it is symmetric in its two arguments, and it satisfies the
triangle inequality whenever the relevant extended Hausdorff distances are finite. These are exactly
what is needed for "shortest path between shapes" to be well posed.

NOT captured: the morphing itself, the restriction to topologically equivalent shapes in three
dimensions, the requirement that intermediate shapes stay homeomorphic, and the existence of a
minimiser.
-/

namespace OMA.S_mo_41501

theorem main : ∀ (X : Type) [MetricSpace X] (s t u : Set X),
    0 ≤ Metric.hausdorffDist s t ∧ Metric.hausdorffDist s t = Metric.hausdorffDist t s ∧
      (Metric.hausdorffEDist s u ≠ ⊤ → Metric.hausdorffEDist u t ≠ ⊤ →
        Metric.hausdorffDist s t ≤ Metric.hausdorffDist s u + Metric.hausdorffDist u t) := by
  sorry

end OMA.S_mo_41501
