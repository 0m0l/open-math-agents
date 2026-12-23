import Mathlib

namespace OMA.S_mo_449685

open MeasureTheory Set
open scoped Asymptotics ContDiff Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def horizontal {d : ℕ} (x : Space (d + 1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

structure InnerGraph {d : ℕ} (E : Set (Space (d + 1))) (p : Space (d + 1)) where
  coordinates : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)
  height : Space d → ℝ
  height_zero : height 0 = 0
  tangent_horizontal : fderiv ℝ height 0 = 0
  local_graph : ∃ ε > 0, ContDiffOn ℝ ∞ height (Metric.ball 0 ε) ∧
    ∀ x ∈ Metric.ball p ε,
      let y := coordinates (x - p)
      (height (horizontal y) < y (Fin.last d) → x ∈ E) ∧
        (x ∈ E → height (horizontal y) ≤ y (Fin.last d))

def IsSmoothSet {d : ℕ} (E : Set (Space (d + 1))) : Prop :=
  ∀ p ∈ frontier E, Nonempty (InnerGraph E p)

noncomputable def meanCurvature {d : ℕ} {E : Set (Space (d + 1))} {p : Space (d + 1)}
    (chart : InnerGraph E p) : ℝ :=
  ∑ i : Fin d, iteratedFDeriv ℝ 2 chart.height 0 (fun _ => EuclideanSpace.single i 1)

noncomputable def excess {n : ℕ} (E : Set (Space n)) (r : ℝ) : ℝ :=
  ∫ u : Metric.sphere (0 : Space n) 1,
    ((Eᶜ).indicator (fun _ => (1 : ℝ))) (r • (u : Space n)) -
      (E.indicator (fun _ => (1 : ℝ))) (r • (u : Space n))
    ∂(volume : Measure (Space n)).toSphere

/--
Source: https://mathoverflow.net/questions/449685
Asked by hamath. Lean statement credit: @evnsnclr.

For a smooth set with the origin on its boundary, the excess is a positive
dimensional constant times the inward mean curvature times the radius, up to
an error that is little-o of the radius squared.

The question defines excess on the sphere of radius r and then explicitly
changes variables to the unit sphere. The definition uses that unit-sphere
integral with Euclidean surface area, `volume.toSphere`. The factor r^(n-1)
cancels under this change of variables. Radii are positive, so the limit
filter is the right-hand neighborhood of zero.

The phrase smooth set with an inner normal is expressed by smooth one-sided
graphs at boundary points. Points on the graph may belong to either side.
Following mlk's comment 1162075, the graph is written in orthonormal
coordinates with horizontal tangent plane, and mean curvature is the
trace of the Hessian. The last coordinate increases into E, so this
uses the sign for which a ball has positive inward curvature. Using the
average of the principal curvatures would rescale the dimensional constant.
Here n = d + 1 with d ≥ 1, as in the asker's reference to an (n-2)-sphere
in comments 1162156 and 1162161. Savin's section 1.1 makes the dimensional
constant positive through its formula for c₀ with a nonnegative radial kernel.

Numeric controls used the signed unit-sphere areas in dimensions two and
three. A half-space gave zero for the excess and the linear term. For unit
balls tangent at the origin, the cap computations compared e(r) with 2r
in dimension two and 2πr in dimension three. For radii 0.2, 0.1, 0.05 and 0.025, the residual
divided by r² decreased from 0.01674 to 0.00208 in dimension two and was zero up to rounding in dimension
three.

Not stated here: the comparison with other notions of excess is a terminology
question. The tentative big-O expansion, derivative identity, and divergence
calculation are proposed steps toward the displayed asymptotic. The asker's
comment 1162156 confirms that the little-o remainder is intended.
-/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ c : ℝ, 0 < c ∧
        ∀ (E : Set (Space (d + 1))), IsSmoothSet E → (0 : Space (d + 1)) ∈ frontier E →
          ∀ chart : InnerGraph E 0,
            (fun r : ℝ => excess E r - c * meanCurvature chart * r)
              =o[𝓝[Set.Ioi 0] (0 : ℝ)] (fun r : ℝ => r ^ 2) := by
  sorry

end OMA.S_mo_449685
