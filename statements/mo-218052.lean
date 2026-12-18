import Mathlib

/-!
# Is every 1-skeleton of a 4-polytope Steinitzian?

Source: https://mathoverflow.net/questions/218052
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (David Richter). A graph is polyhedral if it is simple, planar and 3-connected; by
Steinitz's theorem these are exactly the graphs of 3-dimensional convex polytopes. A graph is
Steinitzian if it has a spanning polyhedral subgraph (same vertex set). Is the 1-skeleton of every
4-dimensional convex polytope Steinitzian? The question also asks the same for `d`-polytopes with
`d ≥ 5`, and records that every complete graph `K_d` with `d ≥ 5` is Steinitzian (for `K_5`, delete
one edge to get the graph of a bipyramid). The question has no answer.

What is formalized: the main question, for 4-dimensional polytopes. Mathlib has no notion of
planarity, so we use Steinitz's theorem to read polyhedral graphs as graphs of 3-dimensional convex
polytopes: the statement says that the edge graph of every 4-dimensional convex polytope has a
spanning subgraph isomorphic to the edge graph of some 3-dimensional convex polytope.

Conventions.
* A `k`-dimensional convex polytope is the convex hull of a finite set `S` of points of `ℝ^k` whose
  affine span is the whole space. Its vertices are the extreme points of the hull, and two distinct
  vertices `u, v` are adjacent when the segment `[u, v]` is an exposed face of the hull.
* A spanning subgraph of `G` is a graph `H ≤ G` on the same vertex type, compared to the 3-polytope's
  graph up to graph isomorphism (which forces the vertex counts to agree).
-/

namespace OMA.S_mo_218052

open Set

/-- The edge graph (1-skeleton) of the polytope `convexHull ℝ S` in `ℝ^k`: its vertices are the
extreme points of the hull, and two distinct vertices are adjacent when the segment between them is
an exposed face of the hull. -/
def edgeGraph {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) :
    SimpleGraph (Set.extremePoints ℝ (convexHull ℝ S)) where
  Adj u v := u ≠ v ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ (u : EuclideanSpace ℝ (Fin k)) v)
  symm := ⟨fun u v (h : u ≠ v ∧ IsExposed ℝ (convexHull ℝ S)
      (segment ℝ (u : EuclideanSpace ℝ (Fin k)) v)) => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun u (h : u ≠ u ∧ _) => h.1 rfl⟩

/-- `S` spans a `k`-dimensional convex polytope: it is finite and its affine span is all of `ℝ^k`. -/
def IsPolytope {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) : Prop :=
  S.Finite ∧ affineSpan ℝ S = ⊤

/-- The 1-skeleton of every 4-dimensional convex polytope has a spanning subgraph that is the graph
of a 3-dimensional convex polytope (a spanning polyhedral subgraph, by Steinitz's theorem). -/
theorem main : ∀ S : Set (EuclideanSpace ℝ (Fin 4)), IsPolytope S →
    ∃ H ≤ edgeGraph S, ∃ T : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope T ∧
      Nonempty (H ≃g edgeGraph T) := by
  sorry

end OMA.S_mo_218052
