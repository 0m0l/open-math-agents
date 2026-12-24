import Mathlib

/-!
# Tree divisibility conjecture (vertex-transitive graphs)

Source: https://github.com/Gillibert/ConjecturesGillibert/blob/main/tree_divisibility_conjecture.tex
(Conjecture 1, Tree Divisibility, the boxed statement; the note is by Luc Gillibert and
Claude Opus 5.5, dated 29/11/2026)

All graphs are finite, simple and connected. A graph is vertex-transitive if its automorphism
group acts transitively on its vertices. Write `τ(G)` for the number of spanning trees of `G`.

Conjecture (Tree Divisibility). Let `G` be a connected vertex-transitive graph on `n` vertices.
Then `4 ∣ n → n ∣ τ(G)`.

Conventions:
- A graph is a Mathlib `SimpleGraph V` (no loops, no multiple edges) on a finite vertex type `V`
  (`[Fintype V]`, `V : Type`), and `n = Fintype.card V`.
- Connected is Mathlib's `G.Connected`, which includes `Nonempty V`. So the graph with no
  vertices (where `4 ∣ 0` would hold) is excluded; the source's graphs are all connected.
- Vertex-transitive is `IsVertexTransitive G`: for all `u v : V` there is an automorphism
  `φ : G ≃g G` with `φ u = v`. This is the definition used in the merged statement
  gillibert-geodesic-deletion and in formal-conjectures' `LovaszConjecture.IsVertexTransitive`.
- A spanning tree of `G` is a graph `T : SimpleGraph V` on the same vertex type with `T ≤ G` and
  `T.IsTree` (connected and acyclic): Mathlib's own encoding of spanning trees, as in
  `SimpleGraph.Connected.exists_isTree_le`. Spanning trees are counted as distinct edge sets
  (labelled, not up to isomorphism), the `τ(G)` of the Matrix-Tree theorem used in the source.
- `numSpanningTrees G` is the `Set.ncard` of that set of trees. For finite `V` the type
  `SimpleGraph V` is finite, so this is the true number (never the junk value `0` that `ncard`
  gives an infinite set); for connected `G` it is at least `1`.
- Divisibility `∣` is in `ℕ`.

Not stated here: the results the note proves, namely Proposition 1 (`p ^ v_p(n) ∣ τ(G)` for odd
primes `p` and `2 ^ (v_2(n) - 1) ∣ τ(G)`, so `n ∣ 2 τ(G)`) and the theorem for Cayley graphs of
abelian groups, and the equivalent form of the conjecture (`n ∣ τ(G)` or `τ(G)` is odd), which
the note derives from Proposition 1.

Credit: @cenyejinxi
-/

namespace OMA.S_gillibert_tree_divisibility

/-- A graph is vertex-transitive if its automorphism group acts transitively on its vertices:
any vertex can be mapped to any other by an automorphism. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- `τ(G)`, the number of spanning trees of `G`: the graphs `T ≤ G` on the same vertex type
that are trees. -/
noncomputable def numSpanningTrees {V : Type*} (G : SimpleGraph V) : ℕ :=
  {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard

/-- Tree divisibility: for a finite connected vertex-transitive graph on `n` vertices,
`4 ∣ n` implies `n ∣ τ(G)`. -/
theorem main :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 4 ∣ Fintype.card V →
        Fintype.card V ∣ numSpanningTrees G := by
  sorry

end OMA.S_gillibert_tree_divisibility
