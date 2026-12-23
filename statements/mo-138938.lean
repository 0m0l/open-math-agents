import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Equivalent paths in graphs

Source: https://mathoverflow.net/questions/138938

The graph is a `SimpleGraph` and the paths are walks, including the
single-vertex walk. As the author clarified in the comments, a face means
a bounded complementary region.

A drawing is encoded by its rotation system, one exterior face per nontrivial
connected component, and the face containing each nested component. The cycles
of the face successor are read as facial boundary walks. Bridges may appear in
both directions, and vertices may repeat. For a region with several boundary
walks, a facial move follows one of those walks, since a graph walk stays in its
connected component. The exterior walk of a nested component bounds a bounded
region of the entire drawing.

Planarity of a rotation system is expressed by the tree–cotree criterion. In
each component, the complementary edges of a primal spanning tree form a
spanning tree in the dual, rooted at the component's exterior face. The
certificate records the depths in that dual tree. Each complementary edge joins
consecutive depths, and every non-exterior face has exactly one parent edge.
These conditions are equivalent to the dual-tree condition: following the
parent edges reaches the exterior root, and a dual cycle would give its
maximal-depth face two parent edges. For a plane component the criterion follows
from planar tree–cotree duality. Conversely the two spanning trees give Euler
characteristic two in the orientable surface of the rotation system, hence a
spherical embedding. Choosing its exterior face gives a plane embedding, and
the nesting data place the resulting components inside the specified bounded
faces. An isolated vertex needs no darts or dual edges.

See Jeff Erickson, *Planar Tree–Cotree Decompositions*,
https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/10-planar-tree-cotree.html
-/

namespace OMA.S_mo_138938

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Reversal of an oriented edge as a permutation. -/
def reverseDart (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

/-- The combinatorial drawing data, with planarity specified separately. -/
structure Drawing (G : SimpleGraph V) where
  next : Equiv.Perm G.Dart
  follows : ∀ d, d.snd = (next d).fst
  vertexRotation : ∀ d e : G.Dart, d.fst = e.fst →
    Equiv.Perm.SameCycle ((reverseDart G).trans next) d e
  boundaryTail : (d : G.Dart) → G.Walk d.snd d.fst
  boundaryOrder : ∀ d,
    List.IsChain (fun e f => next e = f) ((d :: (boundaryTail d).darts) ++ [d])
  boundaryNodup : ∀ d, (d :: (boundaryTail d).darts).Nodup
  boundaryOrbit : ∀ d e, e ∈ d :: (boundaryTail d).darts ↔ next.SameCycle d e
  exterior : Set G.Dart
  exteriorCycle : ∀ d : G.Dart, ∃ e : G.Dart,
    G.connectedComponentMk e.fst = G.connectedComponentMk d.fst ∧
    ∀ f : G.Dart, G.connectedComponentMk f.fst = G.connectedComponentMk d.fst →
      (f ∈ exterior ↔ next.SameCycle e f)
  container : G.ConnectedComponent → Option G.Dart
  nestingDepth : G.ConnectedComponent → ℕ
  containerSpec : ∀ {c d}, container c = some d →
    d ∉ exterior ∧ nestingDepth (G.connectedComponentMk d.fst) < nestingDepth c

/-- A primal spanning forest together with the complementary rooted dual trees. -/
structure TreeCotree (E : Drawing G) where
  tree : SimpleGraph V
  le_graph : tree ≤ G
  acyclic : tree.IsAcyclic
  spans : ∀ {a b}, G.Reachable a b → tree.Reachable a b
  depth : G.Dart → ℕ
  depthOnFace : ∀ {d e}, E.next.SameCycle d e → depth d = depth e
  exteriorDepth : ∀ d, depth d = 0 ↔ d ∈ E.exterior
  adjacentDepth : ∀ d : G.Dart, ¬ tree.Adj d.fst d.snd →
    depth d = depth d.symm + 1 ∨ depth d.symm = depth d + 1
  parentEdge : ∀ d : G.Dart, d ∉ E.exterior → ∃! e : G.Dart,
    E.next.SameCycle d e ∧ ¬ tree.Adj e.fst e.snd ∧ depth e = depth e.symm + 1

/-- A bounded facial boundary walk in the orientation of the face successor. -/
def BoundedBoundary (E : Drawing G) {a : V} (p : G.Walk a a) : Prop :=
  ∃ d : G.Dart, List.IsRotated p.darts (d :: (E.boundaryTail d).darts) ∧
    (d ∉ E.exterior ∨ E.container (G.connectedComponentMk d.fst) ≠ none)

/-- Delete one backtrack, or replace one portion of a bounded face boundary by
the reverse of its complementary portion. Either boundary orientation is allowed. -/
inductive Move (E : Drawing G) {a b : V} : G.Walk a b → G.Walk a b → Prop
  | spur {u v : V} (s : G.Walk a u) (t : G.Walk u b) (h : G.Adj u v) :
      Move E ((s.append (.cons h (.cons h.symm .nil))).append t) (s.append t)
  | face {u v : V} (s : G.Walk a u) (t : G.Walk v b)
      (p : G.Walk u v) (q : G.Walk v u)
      (h : BoundedBoundary E (p.append q) ∨ BoundedBoundary E (p.append q).reverse) :
      Move E ((s.append p).append t) ((s.append q.reverse).append t)

/-- Any two walks with the same endpoints are joined by a finite sequence of
bounded-face moves and backtrack insertions or deletions. -/
theorem main :
    ∀ {W : Type*} [Finite W] (G : SimpleGraph W) (E : Drawing G),
      Nonempty (TreeCotree E) → ∀ {a b : W} (p q : G.Walk a b),
      Relation.ReflTransGen (Relation.SymmGen (Move E)) p q := by
  sorry

end OMA.S_mo_138938
