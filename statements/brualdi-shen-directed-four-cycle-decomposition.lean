import Mathlib

/-!
# Brualdi–Shen conjecture on directed 4-cycle decompositions

Source: https://arxiv.org/abs/2612.27174 (the Brualdi–Shen conjecture as stated in Section 1.1 of
the latest revision, v2; posed in R. A. Brualdi and J. Shen, Disjoint cycles in Eulerian digraphs
and the diameter of interchange graphs, J. Combin. Theory Ser. B 85 (2002), 189–196)

For every pair of positive integers `m, n`, let `K_{m,n}` be the complete bipartite graph with
parts `X, Y` of sizes `m, n`: there is one edge between each `x ∈ X` and `y ∈ Y`, and no edges
within either part. An orientation replaces each edge by exactly one of its two possible directed
arcs. Suppose the orientation is Eulerian, meaning that every vertex has equally many incoming and
outgoing arcs (in-degree equals out-degree). Must its arc set have a partition into directed
4-cycles? A directed 4-cycle consists of four distinct vertices `v₁, v₂, v₃, v₄` and the arcs
`v₁ → v₂`, `v₂ → v₃`, `v₃ → v₄` and `v₄ → v₁`.

In the paper's words: a bipartite tournament is an orientation of a complete bipartite graph; a
`C₄`-packing of a digraph `D` is a collection of pairwise arc-disjoint copies of the directed
4-cycle in `D`, and a `C₄`-decomposition is a `C₄`-packing whose members together cover every arc
of `D`. Brualdi and Shen conjectured that every Eulerian bipartite tournament admits a
`C₄`-decomposition.

Conventions:
- The yes/no question is stated in the affirmative, as Brualdi and Shen conjecture it.
- Vertices are `Fin m ⊕ Fin n`: the part `X` is `Sum.inl`, the part `Y` is `Sum.inr`, and
  `K_{m,n}` is Mathlib's `completeBipartiteGraph (Fin m) (Fin n)`.
- `m` and `n` range over positive natural numbers (`0 < m`, `0 < n`), as in the source. When `m`
  or `n` is odd no Eulerian orientation exists, so those cases hold vacuously; the paper likewise
  notes that only even `m, n` matter.
- An orientation of `K_{m,n}` is a Mathlib `Digraph` `D` on the same vertices whose arcs all join
  vertices adjacent in `K_{m,n}` (so no loops and no arcs inside a part), and which has exactly one
  of the arcs `u → v`, `v → u` for every edge `{u, v}` of `K_{m,n}`.
- Eulerian: `indegree D v = outdegree D v` for every vertex `v`, where the degrees count
  in-neighbours and out-neighbours.
- A directed 4-cycle of `D` is an injective map `c : Fin 4 → V` (four distinct vertices) with an
  arc `c j → c (j + 1)` of `D` for every `j : Fin 4`; addition in `Fin 4` is mod 4, so the arc
  `c 3 → c 0` is included.
- A partition of the arc set into directed 4-cycles is a finite list `c 0, …, c (k - 1)` of
  directed 4-cycles of `D` such that every arc `u → v` of `D` is the arc `c i j → c i (j + 1)` for
  exactly one pair `(i, j)`. So the arc sets of the cycles are pairwise disjoint and cover every
  arc of `D`; in particular no cycle can be listed twice, not even with a rotated starting vertex.

Not stated here: the paper's own theorems (asymptotic `C₄`-packings of Eulerian orientations of
`K_{m,n}` and of Eulerian tournaments, and exact decompositions when `m ≤ 6` or `n ≥ 2 m^7`), which
are proved there; only the open conjecture is stated.

Credit: @cenyejinxi
-/

namespace OMA.S_brualdi_shen_directed_four_cycle_decomposition

/-- `D` is an orientation of the simple graph `G`: every arc of `D` joins two vertices adjacent in
`G`, and each edge `{u, v}` of `G` is replaced by exactly one of the arcs `u → v`, `v → u`. -/
def IsOrientationOf {V : Type} (D : Digraph V) (G : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → G.Adj u v) ∧
    ∀ u v, G.Adj u v → (D.Adj u v ∨ D.Adj v u) ∧ ¬ (D.Adj u v ∧ D.Adj v u)

/-- The outdegree of `v`: the number of out-neighbours. -/
def outdegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj v w)).card

/-- The indegree of `v`: the number of in-neighbours. -/
def indegree {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.Adj w v)).card

/-- `D` is Eulerian: every vertex has equal indegree and outdegree. -/
def IsEulerian {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ v, indegree D v = outdegree D v

/-- `c` is a directed 4-cycle of `D`: four distinct vertices `c 0, c 1, c 2, c 3` with the arcs
`c 0 → c 1`, `c 1 → c 2`, `c 2 → c 3` and `c 3 → c 0` in `D` (indices in `Fin 4`, so `3 + 1 = 0`). -/
def IsDirectedFourCycle {V : Type} (D : Digraph V) (c : Fin 4 → V) : Prop :=
  Function.Injective c ∧ ∀ j : Fin 4, D.Adj (c j) (c (j + 1))

/-- The arc set of `D` admits a partition into directed 4-cycles: there are finitely many directed
4-cycles `c 0, …, c (k - 1)` of `D` such that every arc `u → v` of `D` is the arc
`c i j → c i (j + 1)` for exactly one pair `(i, j)`. -/
def HasDirectedFourCycleDecomposition {V : Type} (D : Digraph V) : Prop :=
  ∃ (k : ℕ) (c : Fin k → Fin 4 → V), (∀ i, IsDirectedFourCycle D (c i)) ∧
    ∀ u v, D.Adj u v → ∃! p : Fin k × Fin 4, c p.1 p.2 = u ∧ c p.1 (p.2 + 1) = v

/-- **Brualdi–Shen conjecture.** Every Eulerian orientation of the complete bipartite graph
`K_{m,n}` (`m, n` positive) admits a partition of its arc set into directed 4-cycles. -/
theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (D : Digraph (Fin m ⊕ Fin n)) [DecidableRel D.Adj],
      IsOrientationOf D (completeBipartiteGraph (Fin m) (Fin n)) → IsEulerian D →
      HasDirectedFourCycleDecomposition D := by
  sorry

end OMA.S_brualdi_shen_directed_four_cycle_decomposition
