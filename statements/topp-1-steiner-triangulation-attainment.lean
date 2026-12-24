import Mathlib

/-!
LeftToSolve topp-1-steiner-triangulation-attainment
Source: https://topp.openproblem.net/p1
Credit: @asieke
-/

namespace OMA.S_topp_1_steiner_triangulation_attainment

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `𝒯` (a finite set of vertex triples) is a triangulation of the convex hull of `W`
whose vertex set is exactly `W`: all cells are nondegenerate triangles, any two cells meet
exactly in the convex hull of their common vertices (so face-to-face), the cells cover the
convex hull of `W` and nothing else, and the points of `W` are exactly the vertices used. -/
structure IsTriangulation (W : Finset Plane) (𝒯 : Finset (Finset Plane)) : Prop where
  card_eq_three : ∀ T ∈ 𝒯, T.card = 3
  nondegenerate : ∀ T ∈ 𝒯, AffineIndependent ℝ ((↑) : T → Plane)
  face_to_face : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯,
    convexHull ℝ (T : Set Plane) ∩ convexHull ℝ (T' : Set Plane)
      = convexHull ℝ ((T : Set Plane) ∩ (T' : Set Plane))
  covers : (⋃ T ∈ 𝒯, convexHull ℝ (T : Set Plane)) = convexHull ℝ (W : Set Plane)
  vertices : ∀ w : Plane, w ∈ W ↔ ∃ T ∈ 𝒯, w ∈ T

/-- The edges of a triangulation: the two-element subsets of its triangles. A finite set, so
an edge shared by two triangles occurs once. -/
noncomputable def edges (𝒯 : Finset (Finset Plane)) : Finset (Finset Plane) :=
  open Classical in 𝒯.biUnion fun T => T.powersetCard 2

/-- Sum of the Euclidean lengths of all edges (the diameter of a two-point set is the
distance between its points). -/
noncomputable def weight (𝒯 : Finset (Finset Plane)) : ℝ :=
  ∑ e ∈ edges 𝒯, Metric.diam (e : Set Plane)

/-- The weights of all triangulations with a finite vertex set containing `V`. -/
def steinerWeights (V : Finset Plane) : Set ℝ :=
  {r | ∃ W : Finset Plane, V ⊆ W ∧ ∃ 𝒯 : Finset (Finset Plane),
    IsTriangulation W 𝒯 ∧ weight 𝒯 = r}

/-- For every finite set of at least three points, no three collinear, the infimum of the
weights of Steiner triangulations is attained. -/
theorem main : ∀ V : Finset Plane, 3 ≤ V.card →
    (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
    ∃ W : Finset Plane, V ⊆ W ∧ ∃ 𝒯 : Finset (Finset Plane),
      IsTriangulation W 𝒯 ∧ IsGLB (steinerWeights V) (weight 𝒯) := by
  sorry

end OMA.S_topp_1_steiner_triangulation_attainment
