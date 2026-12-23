import Mathlib

/-!
# Properties of triangulations of homeomorphic CW complexes

Source: https://mathoverflow.net/questions/339631
-/

namespace OMA.S_mo_339631

universe u v w

/-- A geometric simplicial model in a real coordinate space. -/
structure Model where
  I : Type u
  complex : Geometry.SimplicialComplex ℝ (I → ℝ)

/-- The geometric carrier of a model. -/
def Model.Carrier (K : Model) := ↥K.complex.space

/-- The inclusion of a closed simplex into the geometric carrier. -/
def Model.faceInclusion (K : Model) (s : {s // s ∈ K.complex.faces}) :
    ↥(convexHull ℝ (↑s.val : Set (K.I → ℝ))) → K.Carrier :=
  fun x => ⟨x.val, Geometry.SimplicialComplex.convexHull_subset_space s.property x.property⟩

/-- The weak topology on the realization, i.e. the final topology for the closed simplex inclusions. -/
instance (K : Model) : TopologicalSpace K.Carrier :=
  ⨆ s : {s // s ∈ K.complex.faces},
    TopologicalSpace.coinduced (K.faceInclusion s) inferInstance

/-- Geometric subdivision in a fixed ambient space: the underlying polyhedron is unchanged,
and each new simplex is contained in an old simplex. -/
def IsSubdivision {E : Type u} [AddCommGroup E] [Module ℝ E]
    (L K : Geometry.SimplicialComplex ℝ E) : Prop :=
  L.space = K.space ∧
    ∀ s ∈ L.faces, ∃ t ∈ K.faces,
      convexHull ℝ (↑s : Set E) ⊆ convexHull ℝ (↑t : Set E)

/-- A triangulation of a space is a simplicial model and a homeomorphism from its realization. -/
def Triangulable (X : Type v) [TopologicalSpace X] : Prop :=
  ∃ K : Model.{u}, Nonempty (K.Carrier ≃ₜ X)

theorem main : ∀ {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y],
    Topology.CWComplex (Set.univ : Set X) → Topology.CWComplex (Set.univ : Set Y) →
    Triangulable.{u} X → Triangulable.{u} Y → (X ≃ₜ Y) →
    ∃ (K : Model.{u}) (L S : Geometry.SimplicialComplex ℝ (K.I → ℝ)),
      Nonempty (K.Carrier ≃ₜ X) ∧ Nonempty ((Model.mk K.I L).Carrier ≃ₜ Y) ∧
        IsSubdivision S K.complex ∧ IsSubdivision S L := by sorry

end OMA.S_mo_339631
