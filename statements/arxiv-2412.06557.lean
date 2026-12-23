import Mathlib

/-!
# Hitting cycles through prescribed vertices (undirected vertex version)

Source: https://arxiv.org/abs/2412.06557
Credit: Sudharsan Rajendiran

arXiv:2412.06557 (Hitting cycles through prescribed vertices or edges) proves that for every set
`S` of vertices of a directed graph `D`, the maximum number of vertices of `S` covered by a collection
of vertex-disjoint cycles is at least the minimum size of a vertex set hitting all cycles that contain a
vertex of `S` (S-cycles). Question 1.4 of the paper, called there an open conjecture, asks whether the
same holds for undirected graphs: for every undirected graph `G` and `S ⊆ V(G)`,
`max {|S ∩ V(C)| : C a collection of vertex-disjoint cycles of G} ≥ min {|X| : X hits all S-cycles}`.
We state the affirmative answer.

Conventions: `G` is a finite simple graph. A collection of vertex-disjoint cycles is encoded by the
subgraph `H` it forms: a subgraph in which every vertex has exactly two neighbours (in a finite simple
graph these are exactly the vertex-disjoint unions of cycles; the empty collection is `H = ⊥`), and
`V(C)` is `H.verts`. A cycle through a vertex of `S` is a closed walk `p` with `p.IsCycle` whose support
meets `S`; `X` hits it if `X` meets its support. The statement says there are such `H` and `X` with
`|X| ≤ |S ∩ H.verts|` and `X` hitting every S-cycle, which is equivalent to the max/min inequality.
-/

namespace OMA.S_arxiv_2412_06557

theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Set V),
      ∃ (H : G.Subgraph) (X : Set V),
        (∀ v ∈ H.verts, (H.neighborSet v).ncard = 2) ∧
        X.ncard ≤ (S ∩ H.verts).ncard ∧
        ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∃ s ∈ S, s ∈ p.support) →
          ∃ x ∈ X, x ∈ p.support := by
  sorry

end OMA.S_arxiv_2412_06557
