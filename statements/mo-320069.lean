import Mathlib

/-!
# Are there half-transitive convex polytopes?

Source: https://mathoverflow.net/questions/320069
Credit: @petepp2

A convex polytope is half-transitive if the symmetry group of the polytope acts on its edge graph
vertex- and edge-transitively but not arc-transitively. Do half-transitive polytopes exist?

Encoding:
- The polytope is the convex hull of a finite vertex set `V ⊆ ℝ^d` in convex position (each point
  is the unique maximizer of some linear functional).
- `V` is translated so that its centroid is the origin. Every isometry preserving the polytope
  fixes the centroid, so the symmetries are exactly the linear isometries preserving `V`.
- Two vertices span an edge when some linear functional is maximized over `V` exactly at them.

We state the positive answer.
-/

namespace OMA.S_mo_320069

open RealInnerProductSpace

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `u v` span an edge of the polytope with vertex set `V`. -/
def IsEdge {d : ℕ} (V : Finset (E d)) (u v : E d) : Prop :=
  u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ ∃ c : E d, ⟪c, u⟫ = ⟪c, v⟫ ∧
    ∀ w ∈ V, w ≠ u → w ≠ v → ⟪c, w⟫ < ⟪c, u⟫

/-- `g` is a symmetry of the vertex set `V`. -/
def IsSym {d : ℕ} (V : Finset (E d)) (g : E d ≃ₗᵢ[ℝ] E d) : Prop := ∀ v, v ∈ V ↔ g v ∈ V

/-- MathOverflow 320069: a half-transitive convex polytope exists. -/
theorem main : ∃ (d : ℕ) (V : Finset (E d)),
    ∑ v ∈ V, v = 0 ∧
    (∀ v ∈ V, ∃ c : E d, ∀ w ∈ V, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫) ∧
    (∀ u ∈ V, ∀ v ∈ V, ∃ g, IsSym V g ∧ g u = v) ∧
    (∀ u v x y, IsEdge V u v → IsEdge V x y →
      ∃ g, IsSym V g ∧ ((g u = x ∧ g v = y) ∨ (g u = y ∧ g v = x))) ∧
    (∃ u v x y, IsEdge V u v ∧ IsEdge V x y ∧ ∀ g, IsSym V g → ¬ (g u = x ∧ g v = y)) := by
  sorry

end OMA.S_mo_320069
