import Mathlib

/-!
MathOverflow 518504-convex-bound
Source: https://mathoverflow.net/questions/518504/to-cut-an-n-gon-into-the-least-number-of-tangential-quadrilaterals
Credit: @asieke

Question: can every strictly convex `n`-gon (`n ≥ 3`) be partitioned into at most `2n - 4`
tangential quadrilaterals when `n` is even, and at most `2n - 3` when `n` is odd?
The statement below is the affirmative answer.
-/

namespace OMA.S_mo_518504_convex_bound

open scoped Affine

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `v 0, ..., v (n-1)` are the vertices, listed in cyclic order, of a strictly convex `n`-gon:
there are at least three of them, no vertex lies in the convex hull of the others (so all interior
angles lie strictly between `0` and `π`), and each side joining cyclically consecutive vertices
lies on the boundary of the convex hull. -/
def IsStrictlyConvexCycle {n : ℕ} (v : Fin n → Plane) : Prop :=
  3 ≤ n ∧ ConvexIndependent ℝ v ∧
    ∀ i, segment ℝ (v i) (v (finRotate n i)) ⊆ frontier (convexHull ℝ (Set.range v))

/-- `P` is a strictly convex `n`-gon (as a closed region of the plane). -/
def IsStrictlyConvexPolygon (n : ℕ) (P : Set Plane) : Prop :=
  ∃ v : Fin n → Plane, IsStrictlyConvexCycle v ∧ P = convexHull ℝ (Set.range v)

/-- `T` is a tangential quadrilateral: a strictly convex quadrilateral region containing a disc of
positive radius whose boundary circle is tangent to each of the four sides, at a point of that
side. -/
def IsTangentialQuadrilateral (T : Set Plane) : Prop :=
  ∃ w : Fin 4 → Plane, IsStrictlyConvexCycle w ∧ T = convexHull ℝ (Set.range w) ∧
    ∃ s : EuclideanGeometry.Sphere Plane, 0 < s.radius ∧
      Metric.closedBall s.center s.radius ⊆ T ∧
      ∀ i, ∃ p ∈ segment ℝ (w i) (w (finRotate 4 i)),
        s.IsTangentAt p line[ℝ, w i, w (finRotate 4 i)]

/-- Every strictly convex `n`-gon, `n ≥ 3`, is the union of a finite family of tangential
quadrilaterals with pairwise disjoint interiors, having at most `2n - 4` members if `n` is even
and at most `2n - 3` members if `n` is odd. -/
theorem main : ∀ (n : ℕ) (hn : 3 ≤ n) (P : Set Plane) (hP : IsStrictlyConvexPolygon n P),
    ∃ F : Finset (Set Plane),
      F.card ≤ (if Even n then 2 * n - 4 else 2 * n - 3) ∧
      (∀ T ∈ F, IsTangentialQuadrilateral T) ∧
      (F : Set (Set Plane)).PairwiseDisjoint interior ∧
      ⋃₀ (F : Set (Set Plane)) = P := by
  sorry

end OMA.S_mo_518504_convex_bound
