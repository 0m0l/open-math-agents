import Mathlib

/-!
# Are there arbitrarily large graphs with exactly half of their spanning subgraphs connected?

Source: https://mathoverflow.net/questions/516850 (the question)

For a finite simple graph G = (V, E) with |E| = m, a subset F ⊆ E is connecting if the spanning
subgraph (V, F) is connected, and c(G) is the number of connecting subsets (so c(G) / 2^m is the
all-terminal reliability of G at edge probability 1/2). G is half-connected if c(G) = 2^(m-1), that
is, exactly half of its 2^m spanning subgraphs are connected.

Question. Are there infinitely many integers n for which some simple graph on n
vertices has exactly half of its spanning subgraphs connected?

The source gives examples for n = 2 (an edge, 1 of 2 spanning subgraphs connected), n = 3 (a
triangle, 4 of 8) and n = 7, 8, 9, finds none for n = 4, 5, 6 by exhaustive search, and counts
0, 1, 1, 0, 0, 0, 1, 1, 2, 12 such graphs up to isomorphism for n = 1, ..., 10.

Conventions:
- The yes/no question is stated as the proposition it asks about: the set of n for which some
  simple graph on n vertices is half-connected is infinite. The source conjectures neither answer.
- n ranges over ℕ, and a simple graph on n vertices is a `SimpleGraph (Fin n)` (the property is
  invariant under isomorphism). No graph on 0 vertices is half-connected, and finitely many n do
  not affect the question anyway.
- A spanning subgraph of G is a graph H : SimpleGraph (Fin n) on the same vertex set with H ≤ G
  (every edge of H is an edge of G), as in Mathlib. H ↦ H.edgeSet is a bijection from these onto
  the subsets F of the edge set of G (H is the graph (V, F)), so there are 2^m of them and the
  connected ones are counted by c(G).
- Connected is `SimpleGraph.Connected`: the vertex set is nonempty and any two vertices are joined
  by a walk.
- m = G.edgeSet.ncard is the number of edges of G, and c(G) is the cardinality (`Set.ncard`) of the
  set of connected spanning subgraphs; both sets are finite.
- Half-connected is stated as 2 * c(G) = 2^m rather than c(G) = 2^(m-1): in ℕ the truncated
  subtraction at m = 0 would make the one-vertex graph (c = 1) an example, while the source counts
  no example for n = 1 (1 of 1 is not half).

Numerical check: counting connected spanning subgraphs gives c = 1, 4, 2^12, 2^15, 2^19 for the
graphs the source gives with n = 2, 3, 7, 8, 9 (m = 1, 3, 13, 16, 20), c = 2^26 for the 27-edge
example on 11 vertices found by the proposer, and c = 1 = 2^0 for the one-vertex graph.

Not stated here: the stronger question, raised by the proposer on the site and not in the source,
whether a half-connected graph exists on n vertices for every n ≥ 7.

Credit: @cenyejinxi
-/

namespace OMA.S_half_connected_spanning_subgraphs

/-- c(G): the number of connected spanning subgraphs of G, that is, of connected graphs H on the
vertex set of G with H ≤ G (equivalently, of connecting edge subsets F ⊆ E). -/
noncomputable def connectingCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected}.ncard

/-- G is half-connected: c(G) = 2^(m-1) with m the number of edges of G, stated as 2 * c(G) = 2^m,
that is, exactly half of the 2^m spanning subgraphs of G are connected. -/
def IsHalfConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 * connectingCount G = 2 ^ G.edgeSet.ncard

theorem main : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite := by
  sorry

end OMA.S_half_connected_spanning_subgraphs
