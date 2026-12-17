import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fin.Basic

/-!
# Equal-area and equal-perimeter morphing of convex quadrilaterals

Left to Solve: https://lefttosolve.com/p/mo-437504
MathOverflow: https://mathoverflow.net/questions/437504/constrained-morphing-of-polygons

We state the author's concrete convex-quadrilateral conjecture, using
a rectangle as an intermediate stage and retaining four actual edges.
-/

open Set
open scoped BigOperators

namespace OMA.S_mo_437504

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Vertices := Fin 4 → Point

def cross (p q : Point) : ℝ := p 0 * q 1 - p 1 * q 0

def dot (p q : Point) : ℝ := p 0 * q 0 + p 1 * q 1

/-- Every other vertex is strictly to the left of each oriented edge.
This excludes collinear corners, repetitions, and self-crossings. -/
def IsQuadrilateral (v : Vertices) : Prop :=
  ∀ i j : Fin 4, j ≠ i → j ≠ i + 1 →
    0 < cross (v (i+1) - v i) (v j - v i)

def body (v : Vertices) : Set Point := convexHull ℝ (range v)

noncomputable def area (v : Vertices) : ℝ :=
  (∑ i : Fin 4, cross (v i) (v (i+1))) / 2

noncomputable def perimeter (v : Vertices) : ℝ :=
  ∑ i : Fin 4, dist (v i) (v (i+1))

def IsRectangle (v : Vertices) : Prop :=
  IsQuadrilateral v ∧ v 0 + v 2 = v 1 + v 3 ∧
  dot (v 1 - v 0) (v 3 - v 0) = 0

def ShapeContinuous (V : ℝ → Vertices) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, |s-t| < δ →
      Metric.hausdorffDist (body (V s)) (body (V t)) < ε

/-- Each intermediate body remains a genuine convex quadrilateral,
including at the intermediate rectangle. -/
theorem main :
    ∀ v w : Vertices, IsQuadrilateral v → IsQuadrilateral w →
      area v = area w → perimeter v = perimeter w →
      ∃ V : ℝ → Vertices,
        ShapeContinuous V ∧ body (V 0) = body v ∧ body (V 1) = body w ∧
        IsRectangle (V (1/2)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsQuadrilateral (V t) ∧
          area (V t) = area v ∧ perimeter (V t) = perimeter v := by
  sorry

end OMA.S_mo_437504

