import Mathlib

/-!
# No connected well-ve-covered graph of minimum degree at least three has girth seven

Source: https://arxiv.org/abs/2612.08962 (Conjecture 5.6)

Paper: Y. Büyükçolak and K. Kuenzel, Girth Bounds for Well-ve-Covered Graphs, arXiv:2612.08962v1
(December 2026), Section 2 for the definitions and Section 5 for the conjecture.

All graphs are finite, simple and undirected. `N(v)` is the open and `N[v] = N(v) ∪ {v}` the
closed neighbourhood of a vertex `v`. A vertex `v` ve-dominates an edge `ab` if
`v ∈ N[a] ∪ N[b]`. A set `D ⊆ V(G)` is ve-dominating if every edge of `G` is ve-dominated by
some vertex of `D`. A ve-dominating set is minimal if none of its proper subsets is
ve-dominating. A graph is well-ve-covered if all its minimal independent ve-dominating sets
have the same cardinality. `δ(G)` is the minimum degree and `g(G)` the girth, the length of a
shortest cycle, with `g(G) = ∞` for forests.

Conjecture 5.6: there is no connected well-ve-covered graph `G` with `δ(G) ≥ 3` and
`g(G) = 7`.

(The paper proves, Theorem 3.9, that every connected well-ve-covered graph with `δ(G) ≥ 3` has
`g(G) ≤ 7`; the conjecture would lower this bound to six.)

Conventions:
- A graph is a Mathlib `SimpleGraph V` on a vertex type `V : Type` with `[Fintype V]`.
- `N[v]` is `closedNbhd G v = insert v (G.neighborSet v)`.
- An edge `ab` is an ordered pair of vertices `a`, `b` with `G.Adj a b`; ve-domination of `ab`
  is symmetric in `a` and `b`, so quantifying over such pairs covers every edge exactly as the
  source does.
- Vertex sets are `Finset V` (every subset of the finite vertex set is one), and cardinality
  is `Finset.card`.
- Minimal: no proper subset `D' ⊂ D` is ve-dominating, the source's definition.
- A minimal independent ve-dominating set is an independent set (Mathlib `G.IsIndepSet`, no
  two vertices adjacent) that is a minimal ve-dominating set. Subsets of independent sets are
  independent, so this is the same as being minimal among independent ve-dominating sets.
- Well-ve-covered: any two minimal independent ve-dominating sets have equal cardinality.
- Connected is Mathlib `G.Connected` (which includes a nonempty vertex set).
- `δ(G) ≥ 3` is `3 ≤ G.minDegree`; Mathlib's junk value `minDegree = 0` for an empty vertex
  type never applies, as a connected graph is nonempty.
- `g(G) = 7` is `G.egirth = 7`: Mathlib's extended girth is the length of a shortest cycle and
  `⊤` for acyclic graphs, matching the source's `g(G) = ∞` for forests.
- The source conjectures the negative; `main` states it as: every finite connected graph with
  minimum degree at least three and girth seven is not well-ve-covered. A disproof would
  exhibit a connected well-ve-covered graph with `δ(G) ≥ 3` and `g(G) = 7`.

Not stated here: the companion Conjecture 5.5 (no connected well-ve-covered graph with
`δ(G) ≥ 2` and `g(G) = 8`).

Credit: @cenyejinxi
-/

namespace OMA.S_well_ve_covered_girth_seven

/-- The closed neighbourhood `N[v] = N(v) ∪ {v}`. -/
def closedNbhd {V : Type} (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- The vertex `v` ve-dominates the edge `ab`: `v ∈ N[a] ∪ N[b]`. -/
def VeDominates {V : Type} (G : SimpleGraph V) (v a b : V) : Prop :=
  v ∈ closedNbhd G a ∪ closedNbhd G b

/-- `D` is ve-dominating: every edge `ab` of `G` is ve-dominated by some vertex of `D`. -/
def IsVeDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ a b : V, G.Adj a b → ∃ v ∈ D, VeDominates G v a b

/-- `D` is a minimal ve-dominating set: it is ve-dominating and none of its proper subsets
is. -/
def IsMinimalVeDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsVeDominating G D ∧ ∀ D' : Finset V, D' ⊂ D → ¬ IsVeDominating G D'

/-- `D` is a minimal independent ve-dominating set: an independent set that is a minimal
ve-dominating set. -/
def IsMinimalIndepVeDominating {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsIndepSet (D : Set V) ∧ IsMinimalVeDominating G D

/-- `G` is well-ve-covered: all its minimal independent ve-dominating sets have the same
cardinality. -/
def IsWellVeCovered {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ D₁ D₂ : Finset V, IsMinimalIndepVeDominating G D₁ → IsMinimalIndepVeDominating G D₂ →
    D₁.card = D₂.card

/-- Conjecture 5.6: no finite connected graph with minimum degree at least three and girth
seven is well-ve-covered. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.minDegree → G.egirth = 7 → ¬ IsWellVeCovered G := by
  sorry

end OMA.S_well_ve_covered_girth_seven
