import Mathlib

/-!
# Tetrahedral unions with spherical boundary

Source: https://mathoverflow.net/questions/95287 (IL., 2012-04-26; CC BY-SA).
Credit: @Toolbloxindex

Let a finite collection of closed tetrahedra in real Euclidean 3-space meet along common
faces, with union a topological manifold with boundary. For any subcollection `T`, suppose
the union of the triangular faces belonging to exactly one tetrahedron of `T` is homeomorphic
to the 2-sphere. "Does it follow that $T$ is homeomorphic to a 3d ball?"

Conventions: Tetrahedra and their faces are sets in `EuclideanSpace ℝ (Fin 3)`, represented
by the closed convex hulls of the vertices of Mathlib affine simplices and their faces.
Face dimensions are natural numbers, and the common-face condition is on distinct tetrahedra
with nonempty intersection. Collections are sets of geometric tetrahedra, so incidence
counts distinct tetrahedra. Each union has its subspace topology. The manifold hypothesis
uses the existence of a `ChartedSpace` structure on the ambient union over the closed
Euclidean half-space of dimension 3. The 2-sphere and the closed 3-ball are the unit sphere
and unit closed ball about the origin. Homeomorphism is expressed by `Nonempty` of
Mathlib's `Homeomorph` type.

Not stated here: The follow-up request for a counterexample in the event of a negative answer.
-/

namespace OMA.S_mo_95287

/-- Real Euclidean space of dimension three. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- A closed tetrahedron is the closed realization of an affine 3-simplex. -/
def IsTetrahedron (D : Set Ambient) : Prop :=
  ∃ σ : Affine.Simplex ℝ Ambient 3, D = σ.closedInterior

/-- A closed `n`-face of a tetrahedron is the realization of a sub-simplex on `n + 1` vertices. -/
def IsTetrahedronFace (n : ℕ) (F D : Set Ambient) : Prop :=
  ∃ (σ : Affine.Simplex ℝ Ambient 3) (I : Finset (Fin (3 + 1))) (h : I.card = n + 1),
    (D = σ.closedInterior) ∧ (F = (σ.face h).closedInterior)

/-- The triangles that are faces of exactly one tetrahedron in the subcollection. -/
def boundaryFaces (T : Set (Set Ambient)) : Set (Set Ambient) :=
  {F | ∃! D : Set Ambient, (D ∈ T) ∧ IsTetrahedronFace 2 F D}

theorem main :
    ∀ S : Set (Set Ambient),
      (S.Finite →
        ((∀ D ∈ S, IsTetrahedron D) →
          (S.Pairwise (fun A B => ((A ∩ B).Nonempty →
            ∃ n : ℕ, IsTetrahedronFace n (A ∩ B) A ∧ IsTetrahedronFace n (A ∩ B) B)) →
            (Nonempty (ChartedSpace (EuclideanHalfSpace 3) (⋃₀ S : Set Ambient)) →
              ∀ T : Set (Set Ambient),
                (T ⊆ S →
                  (Nonempty ((⋃₀ (boundaryFaces T) : Set Ambient) ≃ₜ
                      Metric.sphere (0 : Ambient) 1) →
                    Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1))))))) := by
  sorry

end OMA.S_mo_95287
