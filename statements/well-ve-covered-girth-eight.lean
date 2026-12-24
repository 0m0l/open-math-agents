import Mathlib

/-!
# No connected well-ve-covered graph of minimum degree at least two has girth eight

Source: https://arxiv.org/abs/2612.08962 (Conjecture 5.5 of Y. Büyükçolak and K. Kuenzel,
Girth Bounds for Well-ve-Covered Graphs, v1, December 2026)

All graphs are finite, simple and undirected. For a vertex `v`, `N(v)` is its open and
`N[v] = N(v) ∪ {v}` its closed neighbourhood. A vertex `v` ve-dominates an edge `ab` if
`v ∈ N[a] ∪ N[b]`. A set `D ⊆ V(G)` is ve-dominating if every edge of `G` is ve-dominated by
some vertex of `D`, and a ve-dominating set is minimal if none of its proper subsets is
ve-dominating. A graph is well-ve-covered if all its minimal independent ve-dominating sets
(independent sets that are minimal ve-dominating sets) have the same cardinality. `δ(G)` is the
minimum degree and `g(G)` the girth, the length of a shortest cycle, with `g(G) = ∞` for forests.

Conjecture 5.5: there is no connected well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) = 8`.

(The paper proves `g(G) ≤ 9` for every connected well-ve-covered graph with `δ(G) ≥ 2`
(Theorem 3.2), with equality only for the cycle `C₉` (Theorem 4.4); girth eight is left open.)

Conventions:
- A graph is `G : SimpleGraph V` on a finite vertex type `V : Type` (`Fintype V`);
  `DecidableRel G.Adj` is only there so that degrees can be computed.
- Connected is Mathlib's `SimpleGraph.Connected` (it includes that `V` is nonempty).
- `δ(G) ≥ 2` is `2 ≤ G.minDegree`, Mathlib's minimum degree; as `V` is nonempty this says
  that every vertex has degree at least `2`.
- `g(G) = 8` is `G.egirth = 8`, Mathlib's extended girth (the least length of a cycle, `⊤`
  for acyclic graphs, matching the paper's `g(G) = ∞` for forests).
- `N[a]` is `closedNbhd G a = insert a (G.neighborSet a)`.
- Vertex sets are `Set V` and their cardinality is `Set.ncard`, which is the exact size since
  `V` is finite.
- Independent is Mathlib's `SimpleGraph.IsIndepSet`. Minimal is Mathlib's
  `Minimal (IsVeDominating G) D`: `D` is ve-dominating and every ve-dominating subset of `D`
  is all of `D`, i.e. no proper subset is ve-dominating. As subsets of an independent set are
  independent, this is the same as minimality among independent ve-dominating sets.
- Well-ve-covered is stated pairwise: any two minimal independent ve-dominating sets have the
  same cardinality.
- The problem's title asks whether a well-ve-covered graph of minimum degree two can have girth
  eight; the source's hypotheses, used here, are connectedness and minimum degree at least two,
  `δ(G) ≥ 2`. The source conjectures that no such graph has girth eight, so `main` states the
  negative: no finite connected graph with `δ(G) ≥ 2` and girth `8` is well-ve-covered.

Not stated here: Conjecture 5.6 of the same paper (no connected well-ve-covered graph with
`δ(G) ≥ 3` has girth seven), a separate problem.

Credit: @cenyejinxi
-/

namespace OMA.S_well_ve_covered_girth_eight

/-- The closed neighbourhood `N[a] = N(a) ∪ {a}` of a vertex `a` of `G`. -/
def closedNbhd {V : Type*} (G : SimpleGraph V) (a : V) : Set V :=
  insert a (G.neighborSet a)

/-- A vertex `v` ve-dominates the edge `ab` of `G` if `v ∈ N[a] ∪ N[b]`. -/
def VeDominates {V : Type*} (G : SimpleGraph V) (v a b : V) : Prop :=
  v ∈ closedNbhd G a ∪ closedNbhd G b

/-- A set `D` of vertices is ve-dominating if every edge `ab` of `G` is ve-dominated by some
vertex of `D`. -/
def IsVeDominating {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ a b : V, G.Adj a b → ∃ v ∈ D, VeDominates G v a b

/-- `G` is well-ve-covered if all its minimal independent ve-dominating sets (independent sets
that are minimal ve-dominating sets) have the same cardinality. -/
def IsWellVeCovered {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ D₁ D₂ : Set V,
    G.IsIndepSet D₁ → Minimal (IsVeDominating G) D₁ →
    G.IsIndepSet D₂ → Minimal (IsVeDominating G) D₂ →
    D₁.ncard = D₂.ncard

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 ≤ G.minDegree → G.egirth = 8 → ¬ IsWellVeCovered G := by
  sorry

end OMA.S_well_ve_covered_girth_eight
