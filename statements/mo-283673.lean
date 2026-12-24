import Mathlib

/-! # Definition of homogeneous or quasi-uniform or almost uniform measure
Source: https://mathoverflow.net/questions/283673

A standard metric-measure formulation is **uniform volume growth** (in the
sense of a common volume function, as in the heat-kernel literature; see
A. Grigor'yan and A. Telcs, *Two-sided estimates of heat kernels on metric
measure spaces*, Ann. Probab. 40 (2012), 1212–1284). The volume growth
condition here is `V(r)/K ≤ Λ(B(x,r)) ≤ K V(r)`, uniformly in the radius
and center. It is not a power-law growth condition or a doubling condition:
no particular rate of growth of `V` is prescribed. As in the question, we
consider centers in the support, and the common volume function is positive
and finite. The choice of a nondecreasing volume function costs no generality. -/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_283673

theorem main :
    ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] (Λ : Measure X),
      (∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ r : ℝ, 0 < r →
        ∀ x ∈ Λ.support, ∀ y ∈ Λ.support,
          ε * Λ (Metric.ball y r) < Λ (Metric.ball x r)) ↔
      (∃ V : Set.Ioi (0 : ℝ) → ℝ≥0∞, Monotone V ∧
        (∀ r, 0 < V r ∧ V r < ∞) ∧
        ∃ K : ℝ≥0∞, 1 ≤ K ∧ K < ∞ ∧
          ∀ r : Set.Ioi (0 : ℝ), ∀ x ∈ Λ.support,
            K⁻¹ * V r ≤ Λ (Metric.ball x r) ∧ Λ (Metric.ball x r) ≤ K * V r) := by
  sorry

end OMA.S_mo_283673
