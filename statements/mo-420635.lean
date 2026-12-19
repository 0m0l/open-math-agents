import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Sectional curvature from the graphs of barycentric subdivisions

Source: https://mathoverflow.net/questions/420635

Triangulate the plane by dividing every unit square of the integer lattice
along its lower-left to upper-right diagonal. Fix its realization in the
standard coordinates of the plane. This gives the same embedded one-skeleton
at every barycentric subdivision for every smooth Riemannian metric on the
plane, since the realization and subdivision use the fixed coordinates.
The data below retain vertex coordinates as well as adjacency. A comparison
rule may use the entire sequence of graphs, the subdivision index, and the
coordinates of the comparison point.

In dimension two there is one tangent two-plane at each point, so
convergence to sectional curvature requires a real-valued limit there.
It suffices to consider smooth metrics of the form
`dx² + f(x)² dy²` with `f` strictly positive. The definitions use the
coordinate formulas for the Levi-Civita connection and for the sectional
curvature of the coordinate plane.
-/

namespace OMA.S_mo_420635

open Filter Topology
open scoped BigOperators ContDiff

/-- The plane with its fixed standard coordinates. -/
abbrev Plane := ℝ × ℝ

/-- An unweighted graph whose vertices have fixed coordinates in the plane. -/
structure EmbeddedGraph where
  vertices : Set Plane
  graph : SimpleGraph vertices

/-- A smooth Riemannian metric `dx² + f(x)² dy²` in the fixed coordinates.
Its quadratic form is positive definite because `f` is strictly positive. -/
structure WarpedMetric where
  warp : ℝ → ℝ
  smooth : ContDiff ℝ ∞ warp
  positive : ∀ x, 0 < warp x

/-- Metric coefficients. They depend only on the first coordinate. -/
noncomputable def metricEntry (g : WarpedMetric) (i j : Fin 2) : ℝ → ℝ :=
  if i = j then if i = 0 then fun _ => 1 else fun x => g.warp x ^ 2 else fun _ => 0

/-- Coefficients of the inverse diagonal metric matrix. -/
noncomputable def inverseMetricEntry (g : WarpedMetric) (i j : Fin 2) (x : ℝ) : ℝ :=
  if i = j then if i = 0 then 1 else (g.warp x ^ 2)⁻¹ else 0

/-- Coordinate differentiation for coefficients independent of the second coordinate. -/
noncomputable def coordinateDeriv (i : Fin 2) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if i = 0 then deriv f x else 0

/-- The Christoffel symbol with upper index `a` and lower indices `i` and `j`. -/
noncomputable def christoffel (g : WarpedMetric) (a i j : Fin 2) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 2, inverseMetricEntry g a m x *
    (coordinateDeriv i (metricEntry g j m) x +
      coordinateDeriv j (metricEntry g i m) x -
      coordinateDeriv m (metricEntry g i j) x)

/-- Sectional curvature of the unique tangent two-plane.
The numerator is the inner product of `R(∂₀, ∂₁)∂₁` with `∂₀`.
Only its zeroth component contributes because `g₀₀ = 1` and `g₀₁ = 0`. -/
noncomputable def sectionalCurvature (g : WarpedMetric) (p : Plane) : ℝ :=
  let x := p.1
  let curvatureComponent :=
    coordinateDeriv 0 (christoffel g 0 1 1) x -
      coordinateDeriv 1 (christoffel g 0 0 1) x +
      ∑ m : Fin 2, (christoffel g m 1 1 x * christoffel g 0 0 m x -
        christoffel g m 0 1 x * christoffel g 0 1 m x)
  curvatureComponent / (metricEntry g 0 0 x * metricEntry g 1 1 x - metricEntry g 0 1 x ^ 2)

/-- Even for a single fixed subdivision sequence, no graph-based comparison rule
converges to the sectional curvature for every smooth metric. -/
theorem main : ∀ graphs : ℕ → EmbeddedGraph,
    ¬ ∃ estimate : (ℕ → EmbeddedGraph) → ℕ → Plane → ℝ,
      ∀ (g : WarpedMetric) (p : Plane),
        Tendsto (fun n => estimate graphs n p) atTop (𝓝 (sectionalCurvature g p)) := by sorry

end OMA.S_mo_420635
