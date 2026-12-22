import Mathlib

/-!
Source: https://mathoverflow.net/questions/491140
Sas's theorem: https://www.numdam.org/item/CM_1939__6__468_0/

The generalization of the question from triangles to n-gons is answered by Sas's theorem.
Among unit-area compact planar convex bodies, the ellipses are exactly those minimizing
maximal inscribed n-gon area. The value is n sin(2π/n)/(2π).
-/

namespace OMA.S_mo_491140

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsEllipse (C : Set Plane) : Prop :=
  ∃ (p : Plane) (L : Plane ≃ₗ[ℝ] Plane), C = (fun x => p + L x) '' Metric.closedBall 0 1

noncomputable def maximalArea (C : Set Plane) (n : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ vertices : Fin n → Plane, (∀ i, vertices i ∈ C) ∧
    a = volume.real (convexHull ℝ (Set.range vertices))}

noncomputable def regularArea (n : ℕ) : ℝ :=
  (n : ℝ) / (2 * Real.pi) * Real.sin (2 * Real.pi / (n : ℝ))

theorem main :
    ∀ (n : ℕ) (C : Set Plane), 3 ≤ n → IsCompact C → Convex ℝ C → volume C = 1 →
      regularArea n ≤ maximalArea C n ∧ (maximalArea C n = regularArea n ↔ IsEllipse C) := by
  sorry

end OMA.S_mo_491140
