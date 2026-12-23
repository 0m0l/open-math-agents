import Mathlib

/-!
# Erdős–Simonovits girth conjecture

Source: https://arxiv.org/abs/2603.25368 (Conjecture 1.2 of v4, the Erdős girth conjecture, there in
bipartite form; the question below is its formulation on
https://lefttosolve.com/p/erdos-simonovits-girth-conjecture)

For every integer k ≥ 2, do there exist a real constant c_k > 0 and a positive integer N_k such
that, for every integer n ≥ N_k, there is a simple undirected graph on n vertices with at least
c_k n^(1+1/k) edges and no cycle of length at most 2k? Here a cycle of length ℓ consists of ℓ ≥ 3
distinct vertices joined cyclically by edges.

The paper states it as Conjecture 1.2 (citing Erdős, Extremal problems in graph theory, 1964): for
all integers k ≥ 1 and n ≥ 1 there exists a bipartite graph G = (V, E) with |E| ∈ Ω(n^(1+1/k)) and
girth(G) > 2k, where n = |V| by the standing convention of the paper. It remarks that this bipartite
form is equivalent to the usual formulation up to constant factors, since every graph contains a
bipartite subgraph with at least half of its edges, and that the case k = 1 is trivial. The general
formulation appears in Erdős and Simonovits, Compactness results in extremal graph theory,
Combinatorica 2 (1982), 275–288.

Conventions:
- The source conjectures the answer yes; main states that positive proposition.
- k, N and n are natural numbers with 2 ≤ k, 0 < N and N ≤ n, the integer ranges of the question;
  c is a real number with 0 < c. The constants c and N depend on k only; the graph G depends on
  k and n.
- A simple undirected graph on n vertices is a G : SimpleGraph (Fin n); every graph on n vertices
  is isomorphic to one on Fin n.
- The number of edges of G is G.edgeSet.ncard (a finite set here, so ncard is its size), cast to ℝ.
  At least c_k n^(1+1/k) edges is c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ G.edgeSet.ncard, a real power
  (Real.rpow) with base n ≥ N ≥ 1 and k ≥ 2, so no junk value of rpow or of division occurs.
- A cycle of length ℓ is a closed walk p : G.Walk v v with p.IsCycle and p.length = ℓ. Mathlib
  defines IsCycle as a nonempty closed walk with no repeated edge whose vertices, apart from the
  base point at its two ends, are distinct; in a simple graph this is exactly ℓ ≥ 3 distinct
  vertices joined cyclically by edges (Walk.IsCircuit.three_le_length gives ℓ ≥ 3). No cycle of
  length at most 2k is: every cycle p of G has 2 * k < p.length, that is 2k < G.egirth (Mathlib
  extended girth, ⊤ for an acyclic graph), the girth(G) > 2k of the paper.
- The Ω(n^(1+1/k)) of the paper is unfolded as in the question: one constant c_k > 0 and one
  threshold N_k such that the bound holds for every n ≥ N_k.

Not stated here: the bipartiteness that Conjecture 1.2 of the paper requires, and its case k = 1;
the question leaves both out. The two forms are equivalent: a bipartite graph is a simple graph, and
every graph has a bipartite subgraph with at least half of its edges and no new cycles; the case
k = 1 holds with complete bipartite graphs. Also left out is the matching upper bound
O(n^(1+1/k)) (the Moore bound), which the proposer cites as known.

Credit: @cenyejinxi
-/

namespace OMA.S_erdos_simonovits_girth_conjecture

theorem main :
    ∀ k : ℕ, 2 ≤ k →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∃ G : SimpleGraph (Fin n),
          c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ) ∧
            ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → 2 * k < p.length := by
  sorry

end OMA.S_erdos_simonovits_girth_conjecture
