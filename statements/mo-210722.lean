import Mathlib

/-!
# Covering a polytope by convex polytopes with comparable total surface area

Source: https://mathoverflow.net/questions/210722
Credit: @petepp2

Claim (prove or disprove): there is a constant `C(d) > 0` such that every polytope `K` contained
in the unit ball of `ℝ^d` can be covered by countably many convex polytopes `K_i` with
`∑ S(K_i) ≤ C(d) S(K)`, where `S` is surface area.

Here a polytope is a finite union of convex polytopes (it need not be convex), a convex polytope
is the convex hull of a finite set, and the surface area of a set is the `(d-1)`-dimensional
Hausdorff measure of its topological boundary. We state the claim.
-/

namespace OMA.S_mo_210722

open MeasureTheory

/-- A convex polytope: the convex hull of a finite set. -/
def IsConvexPolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ s : Finset (EuclideanSpace ℝ (Fin d)), P = convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d)))

/-- A (possibly non-convex) polytope: a finite union of convex polytopes. -/
def IsPolytope {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ F : Finset (Finset (EuclideanSpace ℝ (Fin d))),
    K = ⋃ s ∈ F, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d)))

/-- Surface area: `(d-1)`-dimensional Hausdorff measure of the boundary. -/
noncomputable def surface {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : ENNReal :=
  Measure.hausdorffMeasure ((d : ℝ) - 1) (frontier K)

/-- MathOverflow 210722: the covering claim holds in every dimension. -/
theorem main : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsPolytope K →
    K ⊆ Metric.closedBall 0 1 →
    ∃ P : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ i, IsConvexPolytope (P i)) ∧ K ⊆ ⋃ i, P i ∧
      ∑' i, surface (P i) ≤ ENNReal.ofReal C * surface K := by
  sorry

end OMA.S_mo_210722
