import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
Source: https://mathoverflow.net/questions/176860
Credit: @Kay0k1

For a surface point use the angular defect formula: its curvature atom is
two pi minus the length of its link, measured by one-dimensional Hausdorff
measure in the angular metric. We assume this geometric identification and
finite length, not smoothability. For any connected nonempty link every
angular distance is bounded by the defect from the cusp threshold. Thus
the cusp condition is equivalent to collapse to a singleton, excluding
even a set bijection with any nontrivial sphere. The estimate follows by
projecting the link onto an interval by distance to a fixed direction.
This does not derive the defect formula from triangle excesses.
-/

namespace OMA.S_mo_176860


open MeasureTheory Set
open scoped ENNReal MeasureTheory

theorem main :
    ∀ (D : Type) [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
      [ConnectedSpace D] (ω : ℝ), μH[1] (univ : Set D) ≠ ∞ →
      ω = 2 * Real.pi - (μH[1] (univ : Set D)).toReal →
      (∀ x y : D, dist x y ≤ 2 * Real.pi - ω) ∧
      (ω = 2 * Real.pi ↔ Subsingleton D) := by
  sorry

end OMA.S_mo_176860
