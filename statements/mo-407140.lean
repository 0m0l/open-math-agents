import Mathlib

/-!
# An inequality on the number of vertex colorings of planar graphs

Source: https://mathoverflow.net/questions/407140
Credit: Sudharsan Rajendiran

Conjecture (asked on MathOverflow, supported by the asker's numerical verification): let `G` be a
simple maximal planar graph, `P(G, 4)` its number of proper vertex colorings with four colors, and
`v` a vertex of degree `5`. Then `P(G - v, 4) ≤ 4 P(G, 4)`.

Conventions:
* graphs are finite simple graphs on a `Fintype` vertex type;
* planarity is expressed by a straight-line embedding in `ℝ × ℝ` (by Fáry's theorem a finite
  simple graph is planar iff it has one): an injective vertex placement such that no vertex lies on
  the segment of an edge not incident to it, and two distinct edge segments meet only in common
  endpoints;
* `G` is maximal planar if it is planar and adding any single missing edge `uw` (`u ≠ w`) gives a
  non-planar graph;
* `P(H, 4)` counts maps `c : V → Fin 4` with `c u ≠ c w` for every edge `uw`;
* `G - v` is the induced subgraph on the vertices other than `v`.
-/

namespace OMA.S_mo_407140

/-- `p` is a straight-line planar embedding of `G` in the plane `ℝ × ℝ`. -/
def IsStraightLineEmbedding {V : Type} (G : SimpleGraph V) (p : V → ℝ × ℝ) : Prop :=
  Function.Injective p ∧
  (∀ x a b : V, G.Adj a b → x ≠ a → x ≠ b → p x ∉ segment ℝ (p a) (p b)) ∧
  (∀ a b c d : V, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ z ∈ segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d),
      z ∈ ({p a, p b} : Set (ℝ × ℝ)) ∩ {p c, p d})

/-- `G` is planar (has a straight-line embedding, equivalent to planarity by Fáry's theorem). -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → ℝ × ℝ, IsStraightLineEmbedding G p

/-- `G` is maximal planar: planar, and adding any missing edge destroys planarity. -/
def IsMaximalPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  IsPlanar G ∧ ∀ u w : V, u ≠ w → ¬ G.Adj u w → ¬ IsPlanar (G ⊔ SimpleGraph.edge u w)

open Classical in
/-- `P(G, 4)`: the number of proper vertex colorings of `G` with colors `Fin 4`. -/
noncomputable def numColorings4 {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun c : V → Fin 4 => ∀ u w : V, G.Adj u w → c u ≠ c w).card

open Classical in
/-- The conjecture: for a finite maximal planar graph `G` and a vertex `v` of degree `5`,
`P(G - v, 4) ≤ 4 P(G, 4)`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (v : V),
      IsMaximalPlanar G → G.degree v = 5 →
        numColorings4 (G.induce {w : V | w ≠ v}) ≤ 4 * numColorings4 G := by
  sorry

end OMA.S_mo_407140
