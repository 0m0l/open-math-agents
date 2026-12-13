import Mathlib

/-!
# Connectivity of the union and intersection of abstract simplicial complexes

Source https://mathoverflow.net/questions/498181, asked by Connor.

The connectivity of the union is at least the minimum of the two connectivities
and one plus the connectivity of the intersection.

The question says for every triangulation of S^i for -1 ≤ i ≤ k. We use arbitrary
triangulations via homeomorphisms from barycentric realizations, with finite vertex
types since the open vertex stars of a triangulation cover the compact sphere or ball
and each vertex lies only in its own open star. We model S^i as the unit sphere and
B^{i+1} as the closed unit ball in Euclidean dimension i+1.
In dimension zero these are the empty space and a point, so the i = -1 condition
tests whether the target has a vertex.

The question asks for complexes C and D and takes their union and intersection.
Both have a common ambient vertex type, with actual vertices given by their
singleton faces. Mathlib stores only nonempty faces, which suffice for both the
realization and the simplicial map condition. The condition on f is that the
vertex image of each face is a face, allowing vertices to be identified.

The question requires T' to be the same as T on the boundary and f' to restrict
to f. The vertex embedding carries each face of T to a face of the ball complex.
The coordinate equivalence identifies its realization precisely with the boundary,
with the same homeomorphism to the sphere, and the vertex maps agree there.

For the maximum k in the definition of connectivity we take the supremum of the
qualifying integers in ℤ with an added top. Every integer below -1 qualifies
vacuously, so a complex with no vertices has connectivity -2. The top represents
connectivity in every finite degree and is unchanged by adding one.

A Python control enumerated all 19 complexes supported on three labelled vertices
and compared both sides on all 361 ordered pairs, with 229 equalities and no failures.
The computation used connectivity -2 for the empty complex, -1 for disconnected
complexes, 0 for the unfilled triangle, and ∞ for trees and the filled triangle.
-/

namespace OMA.S_mo_498181

universe u

/-- The union of the standard faces in barycentric coordinates. -/
abbrev Realization {W : Type} [Fintype W] (K : AbstractSimplicialComplex W) :=
  {x : W → ℝ // x ∈ stdSimplex ℝ W ∧
    ∃ s ∈ K.faces, ∀ w, x w ≠ 0 → w ∈ s}

structure SphereTriangulation (n : ℕ) where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  complex : AbstractSimplicialComplex Vertex
  homeo : Realization complex ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

instance {n : ℕ} (T : SphereTriangulation n) : Fintype T.Vertex :=
  T.vertexFintype

def IsSimplicialMap {W : Type} {V : Type u} (T : AbstractSimplicialComplex W)
    (C : PreAbstractSimplicialComplex V) (f : W → V) : Prop := by
  classical
  exact ∀ s ∈ T.faces, s.image f ∈ C.faces

def HasBallExtension {n : ℕ} {V : Type u} (T : SphereTriangulation n)
    (C : PreAbstractSimplicialComplex V) (f : T.Vertex → V) : Prop :=
  ∃ (W : Type) (vertexFintype : Fintype W),
    letI := vertexFintype
    ∃ (B : AbstractSimplicialComplex W) (j : T.Vertex ↪ W)
      (h : Realization B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (g : W → V),
      (∀ s ∈ T.complex.faces, s.map j ∈ B.faces) ∧
      (∀ (x : Realization T.complex) (y : Realization B),
        (h y).val = (T.homeo x).val ↔
          (∀ v, y.val (j v) = x.val v) ∧
          (∀ w ∉ Set.range j, y.val w = 0)) ∧
      IsSimplicialMap B C g ∧
      (∀ v, g (j v) = f v)

def IsKConnected {V : Type u} (C : PreAbstractSimplicialComplex V) (k : ℤ) : Prop :=
  ∀ i : ℤ, -1 ≤ i → i ≤ k →
    ∀ (T : SphereTriangulation (i + 1).toNat) (f : T.Vertex → V),
      IsSimplicialMap T.complex C f → HasBallExtension T C f

noncomputable def conn {V : Type u} (C : PreAbstractSimplicialComplex V) : WithTop ℤ :=
  sSup ((fun k : ℤ => (k : WithTop ℤ)) '' {k | IsKConnected C k})

theorem main :
    ∀ {V : Type u} (C D : PreAbstractSimplicialComplex V),
      min (conn C) (min (conn D) (conn (C ⊓ D) + 1)) ≤ conn (C ⊔ D) := by
  sorry

end OMA.S_mo_498181
