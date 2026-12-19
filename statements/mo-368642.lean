import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# A smooth boundary trace is insufficient for a boundary shape derivative

Source: https://mathoverflow.net/questions/368642

This answers the sufficiency question for the boundary trace condition in
equation (2). The domain is the unit disk and the smooth deformation is
`z ↦ (1+t)z`. Complex numbers represent the Euclidean plane. The integral
uses the speed of the circle parametrization, hence it is an arclength
integral. The constant function one gives a smooth extension of the trace.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace OMA.S_mo_368642

/-- The boundary integral on the disk of radius `1+t`, in arclength coordinates. -/
def diskBoundaryIntegral (f : ℂ → ℝ) (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi,
    f (circleMap 0 (1 + t) θ) * ‖deriv (circleMap 0 (1 + t)) θ‖

theorem main :
    ∃ f : ℂ → ℝ, Continuous f ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, f z = 1) ∧
      Tendsto (fun t => (diskBoundaryIntegral f t - diskBoundaryIntegral f 0) / t)
        (𝓝[>] (0 : ℝ)) atTop := by
  sorry

end OMA.S_mo_368642
