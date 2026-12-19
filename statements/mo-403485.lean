import Mathlib

/-!
# An area-maximizing constant-width body inside a triangle

Source: https://mathoverflow.net/questions/403485
Credit: @EHRobinson

R. Nandakumar's explicit conjecture concerns the area enclosed by an inscribed
curve. Competitors may have different widths. Among all maximizing bodies it
suffices for one to be a Reuleaux polygon, possibly irregular.
-/

namespace OMA.S_mo_403485

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar convex body of positive constant width w. In each unit direction
the scalar projection of the body is a closed interval of length w. -/
def BodyOfWidth (K : Set Plane) (w : ℝ) : Prop :=
  0 < w ∧ IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ u : Plane, ‖u‖ = 1 → ∃ a : ℝ,
      (fun x : Plane => inner ℝ u x) '' K = Set.Icc a (a + w)

/-- Finite disk description of a Reuleaux polygon. The common disk radius
equals the width of the resulting body. -/
def ReuleauxPolygon (K : Set Plane) (w : ℝ) : Prop :=
  BodyOfWidth K w ∧ ∃ centers : Finset Plane, centers.Nonempty ∧
    K = {x | ∀ c ∈ centers, x ∈ Metric.closedBall c w}

/-- Each nondegenerate closed triangle admits an inscribed Reuleaux polygon
whose area dominates every inscribed convex body of constant width. -/
theorem main :
    ∀ T : Affine.Triangle ℝ Plane, ∃ (K : Set Plane) (w : ℝ),
      ReuleauxPolygon K w ∧ K ⊆ T.closedInterior ∧
      ∀ (L : Set Plane) (v : ℝ), BodyOfWidth L v → L ⊆ T.closedInterior →
        MeasureTheory.volume L ≤ MeasureTheory.volume K := by
  sorry

end OMA.S_mo_403485
