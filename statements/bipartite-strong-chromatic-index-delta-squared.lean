import Mathlib

/-!
# Is the strong chromatic index of every bipartite graph at most the square of its maximum degree?

Source: https://arxiv.org/abs/2612.15484 (Section 1, page 2: the conjecture of Faudree, Schelp,
Gyárfás and Tuza that the paper records as open; not the paper's own Conjecture 1.1)

All graphs are finite and simple. Two distinct edges of a graph `G` conflict if they are incident
(share an endpoint) or, not being incident, are joined by a third edge. A strong edge colouring
of `G` is an assignment of colours to the edges of `G` such that any two conflicting edges
receive different colours; equivalently, every colour class is an induced matching. The strong
chromatic index `χ'_s(G)` is the least number of colours in a strong edge colouring of `G`, and
`Δ(G)` is the maximum degree of `G`. Faudree, Schelp, Gyárfás and Tuza (The strong chromatic
index of graphs, Ars Combin. 29 (1990) 205-211) conjectured that every bipartite graph `G`
satisfies `χ'_s(G) ≤ Δ(G)^2`; the problem asks whether this is true. The bound is attained by
the complete bipartite graph `K_{Δ,Δ}`, whose edges pairwise conflict.

Conventions:
- The yes/no question is stated in the positive, conjectured direction: `main` asserts the bound
  for every finite simple bipartite graph.
- A finite simple graph is `G : SimpleGraph V` with `V : Type` and `[Fintype V]`. Isolated
  vertices, disconnected graphs and graphs with no edges are included; for an edgeless graph
  both sides are `0`.
- Bipartite is Mathlib's `G.IsBipartite`, which is `G.Colorable 2`: the vertex set splits into
  two parts with every edge going between them.
- `Δ(G)` is Mathlib's `G.maxDegree` (it is `0` when `V` is empty), and `Δ(G)^2` is computed in `ℕ`
  and then cast to `ℕ∞`.
- The edges of `G` are the elements of `G.edgeSet` (unordered pairs in `Sym2 V`). Two edges
  `e ≠ f` conflict iff some endpoint `u` of `e` and some endpoint `v` of `f` have `u = v`
  (incident edges) or `G.Adj u v` (joined by the edge `uv`; when `e` and `f` are not incident this
  edge differs from both, so it is a third edge). `strongConflictGraph G` is this conflict graph
  on `G.edgeSet`, that is, the square of the line graph `G.lineGraph`.
- A strong edge colouring of `G` with colour set `α` is exactly a proper colouring
  `(strongConflictGraph G).Coloring α`, so `χ'_s(G)` is `strongChromaticIndex G`, defined as
  `(strongConflictGraph G).chromaticNumber`, the least `n` such that `n` colours suffice
  (an element of `ℕ∞`, finite here because `G.edgeSet` is finite).

Not stated here: the stronger bounds quoted on the problem page as context, namely `pq` with
`p`, `q` the maximum degrees in the two parts (Brualdi and Quinn Massey) and `⌊θ(G)^2/4⌋` with
`θ(G)` the maximum degree sum over an edge (the paper's Conjecture 1.1).

Credit: @cenyejinxi
-/

namespace OMA.S_bipartite_strong_chromatic_index_delta_squared

/-- The conflict graph on the edges of `G`: two edges `e` and `f` are adjacent when they are
distinct and either share an endpoint or are joined by an edge of `G`, i.e. some endpoint `u`
of `e` and some endpoint `v` of `f` satisfy `u = v` or `G.Adj u v`. A strong edge colouring of
`G` is a proper vertex colouring of this graph. -/
def strongConflictGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∃ u ∈ (e : Sym2 V), ∃ v ∈ (f : Sym2 V), u = v ∨ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, h⟩ =>
    ⟨hne.symm, v, hv, u, hu, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The strong chromatic index `χ'_s(G)`: the least number of colours in a strong edge colouring
of `G`, i.e. the chromatic number of `strongConflictGraph G`. -/
noncomputable def strongChromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  (strongConflictGraph G).chromaticNumber

/-- Conjecture of Faudree, Schelp, Gyárfás and Tuza: every finite simple bipartite graph `G`
satisfies `χ'_s(G) ≤ Δ(G)^2`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBipartite →
      strongChromaticIndex G ≤ ((G.maxDegree ^ 2 : ℕ) : ℕ∞) := by
  sorry

end OMA.S_bipartite_strong_chromatic_index_delta_squared
