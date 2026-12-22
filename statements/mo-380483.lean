import Mathlib

/-!
# Convex spherical neighborhood in Alexandrov spaces

Source: https://mathoverflow.net/questions/380483 (Totoro, 5 January 2021)
Credit: @sobrien032

Question. Let $X$ be an Alexandrov space with curvature $\ge k$. For any point
$p \in X$, can we find a constant $r>0$ such that $B(p,r)$ is geodesically convex?

Here, geodesically convex means for every two points $x,y\in B(p,r)$, there exists
a minimizing geodesic between them which lies in $B(p,r)$.

`main` states the affirmative answer for every real lower curvature bound `k`.

An Alexandrov space with curvature at least `k` is read as a complete geodesic
metric space with global lower triangle comparison with the simply connected
surface of curvature `k`. The source places no dimension bound on the space.
Completeness together with the existence of exact metric midpoints gives the
geodesic condition by extending an isometric dyadic subdivision of each segment.

Comparison is expressed at every midpoint of every side. The inequalities use
the Euclidean squared-distance identity and its spherical cosine and hyperbolic
cosine counterparts. In positive curvature the model is required for triangles
of perimeter strictly less than `2 * π / √k`. For these triangles the quantities
being compared lie in the range on which cosine decreases, and the cosine
denominator at a model midpoint is positive. Midpoint comparison implies
comparison at every fraction of the side by dyadic subdivision and continuity.
The spherical and hyperbolic midpoint formulas have positive coefficients on
the admissible range, so the same subdivision applies to both.

`B(p,r)` is Mathlib's open metric ball. A minimizing geodesic is parametrized at
constant speed on the closed unit interval, and its entire image must lie in
the ball. The radius can depend on the center. All parts of the claim are stated.
-/

namespace OMA.S_mo_380483

/-- Lower comparison with a model triangle at the midpoint of the side of length `c`.
Here `a` and `b` are the other side lengths and `d` is the actual distance from the
opposite vertex to the midpoint. -/
noncomputable def MidpointComparison (k a b c d : ℝ) : Prop :=
  if 0 < k then
    (a + b + c) * Real.sqrt k < 2 * Real.pi →
      2 * Real.cos (c * Real.sqrt k / 2) * Real.cos (d * Real.sqrt k) ≤
        Real.cos (a * Real.sqrt k) + Real.cos (b * Real.sqrt k)
  else if k < 0 then
    Real.cosh (a * Real.sqrt (-k)) + Real.cosh (b * Real.sqrt (-k)) ≤
      2 * Real.cosh (c * Real.sqrt (-k) / 2) * Real.cosh (d * Real.sqrt (-k))
  else
    (a ^ 2 + b ^ 2) / 2 - c ^ 2 / 4 ≤ d ^ 2

/-- Complete geodesic metric spaces with the stated lower Alexandrov curvature bound. -/
structure AlexandrovAtLeast (k : ℝ) (X : Type*) [MetricSpace X] : Prop where
  complete : CompleteSpace X
  midpoint : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2
  lowerComparison : ∀ q x y m : X,
    dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    MidpointComparison k (dist x q) (dist y q) (dist x y) (dist m q)

/-- Every pair in the set can be joined by a minimizing geodesic in the set. -/
def GeodesicallyConvex {X : Type*} [MetricSpace X] (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ γ : Set.Icc (0 : ℝ) 1 → X,
    γ ⟨0, by simp⟩ = x ∧ γ ⟨1, by simp⟩ = y ∧
    (∀ u v, dist (γ u) (γ v) = dist u v * dist x y) ∧
    ∀ u, γ u ∈ s

theorem main : ∀ (k : ℝ) (X : Type*) [MetricSpace X], AlexandrovAtLeast k X →
    ∀ p : X, ∃ r : ℝ, 0 < r ∧ GeodesicallyConvex (Metric.ball p r) := by
  sorry

end OMA.S_mo_380483
