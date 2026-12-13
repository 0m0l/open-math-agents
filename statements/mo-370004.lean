import Mathlib

/-!
Source: https://mathoverflow.net/questions/370004

For an arrangement of lines in the plane, an inducing polygon is a simple polygon each of whose
edges lies on a line of the arrangement and such that every line of the arrangement contains an
edge of it. The question asks, for arrangements of n lines in general position (no two lines
parallel, no three through one point), for upper and lower bounds on the number of inducing
polygons, and then names an easier question: does any arrangement ever have more than one convex
inducing polygon? This file states that named question only; the counting question with its
bounds is not addressed here.

Encoding. The arrangement has n lines indexed by Fin n; line i is the set of points (x, y) with
a i * x + b i * y = c i, where a i and b i are not both zero. General position means
a i * b j - a j * b i is nonzero for distinct i and j (no two lines parallel) and no point lies on
three distinct lines.

A polygon is taken as the closed plane region it bounds; a convex polygon is determined by this
region. A convex polygon is the intersection of the closed half-planes bounded by its edge lines
and containing it. If its edge lines are exactly the lines of the arrangement, then it is the
intersection, over all i, of one of the two closed sides of line i, that is the set where
s i * (a i * x + b i * y - c i) is at most 0 for signs s i equal to 1 or -1; it is bounded; and
its edge on line i is its intersection with line i, which contains two distinct points.
Conversely, such a bounded intersection of half-planes meeting every line in two distinct points
is a convex polygon with nonempty interior (with at least two lines it cannot lie inside one
line, since two non-parallel lines each meet it in two points; with fewer lines no such set is
bounded), every edge of it lies on a line of the arrangement, and line i
contains its edge on line i. So IsConvexInducingPolygon below says exactly that P is the region of
a convex inducing polygon of the arrangement.

main asserts that some arrangement of lines in general position has two different convex inducing
polygons. This was not answered on MathOverflow: the one posted answer discusses the dual graph,
an integer program, and a general bound on the complexity of many cells, but does not settle it.
It is settled here: main is false, so every arrangement in general position has at most one
convex inducing polygon.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_370004

/-- The point `p` lies on line `i` of the arrangement given by `a`, `b`, `c`. -/
def OnLine {n : ℕ} (a b c : Fin n → ℝ) (i : Fin n) (p : ℝ × ℝ) : Prop :=
  a i * p.1 + b i * p.2 = c i

/-- The lines form an arrangement in general position: each equation defines a line, no two
lines are parallel, and no point lies on three distinct lines. -/
def GeneralPosition {n : ℕ} (a b c : Fin n → ℝ) : Prop :=
  (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
  (∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0) ∧
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ p : ℝ × ℝ,
    OnLine a b c i p → OnLine a b c j p → ¬ OnLine a b c k p

/-- `P` is the region of a convex inducing polygon: the intersection over all lines of one closed
side of each line, bounded, and meeting every line in at least two distinct points. -/
def IsConvexInducingPolygon {n : ℕ} (a b c : Fin n → ℝ) (P : Set (ℝ × ℝ)) : Prop :=
  (∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      P = {p | ∀ i, s i * (a i * p.1 + b i * p.2 - c i) ≤ 0}) ∧
  Bornology.IsBounded P ∧
  ∀ i, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ OnLine a b c i p ∧ OnLine a b c i q

theorem main : ∃ (n : ℕ) (a b c : Fin n → ℝ), GeneralPosition a b c ∧
    ∃ P Q : Set (ℝ × ℝ), IsConvexInducingPolygon a b c P ∧ IsConvexInducingPolygon a b c Q ∧
      P ≠ Q := by
  sorry

end OMA.S_mo_370004
