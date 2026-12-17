import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Data.Set.Card

/-!
# Signed tetrahedral decompositions of simplicial polyhedra

Source: https://mathoverflow.net/questions/346231
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The boundary of a compact polyhedral solid is triangulated by a finite
geometric simplicial complex. Can the solid be represented as the
difference of two finite unions of tetrahedra on those same vertices?
We take the closure of the set difference to retain the boundary of the
solid when the tetrahedra in both unions are closed.
-/

namespace OMA.S_mo_346231

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The union of the convex hulls of the specified vertex sets. -/
def tetrahedralUnion (family : Finset (Finset E3)) : Set E3 :=
  ⋃ s ∈ family, convexHull ℝ (s : Set E3)

/-- The family consists of full-dimensional tetrahedra with vertices in `V`. -/
def UsesTetrahedraOn (family : Finset (Finset E3)) (V : Set E3) : Prop :=
  ∀ s ∈ family, s.card = 4 ∧ (s : Set E3) ⊆ V ∧ AffineIndependent ℝ (fun x : s => (x : E3))

theorem main :
    ∀ (S : Set E3) (K : Geometry.SimplicialComplex ℝ E3),
      IsCompact S →
      (interior S).Nonempty →
      S = closure (interior S) →
      K.faces.Finite →
      frontier S = K.space →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) K.space) →
      (∀ s ∈ K.facets, s.card = 3) →
      (∀ e ∈ K.faces, e.card = 2 → {s ∈ K.facets | e ⊆ s}.ncard = 2) →
      ∃ positive negative : Finset (Finset E3),
        UsesTetrahedraOn positive K.vertices ∧ UsesTetrahedraOn negative K.vertices ∧
          S = closure (tetrahedralUnion positive \ tetrahedralUnion negative) := by
  sorry

end OMA.S_mo_346231
