import OMAStatements.S_mo_413206
import Mathlib

/-!
# Hadwiger's conjecture for hypergraphs reduces to ordinary graphs

A hypergraph `(V, E)` is *not* `C`-colourable when every map `V → C` is constant on some edge with
at least two vertices.  The conjecture asks for `|C|` pairwise disjoint, nonempty, internally
connected vertex sets, any two of which are met by a common edge (a "complete minor" of size `|C|`).

The key observation is that nothing is lost by passing to the *2-section* of the hypergraph, the
ordinary graph `G*` in which two distinct vertices are adjacent when some edge contains both:

* every proper colouring of `G*` is a colouring of the hypergraph (an edge with two vertices
  `x ≠ y` forces `col x ≠ col y`), so a hypergraph that is not `C`-colourable has a 2-section that
  is not `C`-colourable;
* a set that is connected in `G*` is connected in the hypergraph, and two sets joined by an edge of
  `G*` are met by a common hyperedge.

Hence the hypergraph statement is *equivalent* to the classical Hadwiger-type statement for simple
graphs: if `G` is not `C`-colourable, then `G` has `|C|` pairwise disjoint nonempty connected
branch sets that are pairwise joined by an edge.

* `H1` is that graph statement when `|C| ≤ 2` (a single vertex, respectively one edge, is the
  required minor; an edge exists because a graph without edges is colourable by any nonempty `C`).
* `H2` is the same graph statement when `|C| > 2`, the genuinely open core.
-/

-- Credit: @longvvy

namespace OMA.R_mo_413206_R1

/-- Complete-minor statement for graphs and at most two colours. -/
def H1 : Prop :=
  ∀ (V C : Type) [Nonempty V] [Nonempty C] (G : SimpleGraph V),
    Cardinal.mk C ≤ 2 → ¬ Nonempty (G.Coloring C) →
    ∃ S : C → Set V, (∀ i, (S i).Nonempty) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, (G.induce (S i)).Connected) ∧
      ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j, G.Adj x y

/-- Complete-minor statement for graphs and more than two colours. -/
def H2 : Prop :=
  ∀ (V C : Type) [Nonempty V] [Nonempty C] (G : SimpleGraph V),
    2 < Cardinal.mk C → ¬ Nonempty (G.Coloring C) →
    ∃ S : C → Set V, (∀ i, (S i).Nonempty) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, (G.induce (S i)).Connected) ∧
      ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j, G.Adj x y

section

/-- The 2-section of a hypergraph: two vertices are adjacent when some edge contains both. -/
private lemma sec_not_colourable {V C : Type} (E : Set (Set V))
    (hnc : ¬ ∃ c : V → C, OMA.S_mo_413206.IsColouring E c) :
    ¬ Nonempty ((SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).Coloring C) := by
  rintro ⟨col⟩
  refine hnc ⟨col, fun e he hne => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  exact ⟨x, hx, y, hy, col.valid ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, Or.inl ⟨e, he, hx, hy⟩⟩)⟩

/-- Adjacency in the 2-section yields a hyperedge containing both endpoints. -/
private lemma sec_adj {V : Type} (E : Set (Set V)) {x y : V}
    (h : (SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).Adj x y) :
    ∃ e ∈ E, x ∈ e ∧ y ∈ e := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨e, he, hx, hy⟩ | ⟨e, he, hy, hx⟩
  · exact ⟨e, he, hx, hy⟩
  · exact ⟨e, he, hx, hy⟩

/-- A set connected in the 2-section is connected in the hypergraph. -/
private lemma sec_connected {V : Type} (E : Set (Set V)) (T : Set V)
    (h : ((SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).induce T).Connected) :
    OMA.S_mo_413206.InducedConnected E T := by
  intro X hXT hXne hXT'
  obtain ⟨x, hx⟩ := hXne
  obtain ⟨y, hyT, hyX⟩ : ∃ y ∈ T, y ∉ X := by
    by_contra hcon
    exact hXT' (Set.Subset.antisymm hXT fun z hz => by_contra fun hzX => hcon ⟨z, hz, hzX⟩)
  obtain ⟨p⟩ := h.preconnected ⟨x, hXT hx⟩ ⟨y, hyT⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {v : T | v.1 ∈ X} hx hyX
  have hadj : (SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).Adj d.fst.1 d.snd.1 :=
    d.adj
  obtain ⟨e, he, hxe, hye⟩ := sec_adj E hadj
  exact ⟨e, he, ⟨_, hxe, h1⟩, ⟨_, hye, d.snd.2, h2⟩⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_413206.main := by
  intro h1 h2 V C _ _ E _ hnc
  have hnc' := sec_not_colourable E hnc
  obtain ⟨S, hne, hdisj, hconn, hadj⟩ : ∃ S : C → Set V, (∀ i, (S i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, ((SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).induce (S i)).Connected) ∧
      ∀ i j, i ≠ j → ∃ x ∈ S i, ∃ y ∈ S j,
        (SimpleGraph.fromRel fun x y : V => ∃ e ∈ E, x ∈ e ∧ y ∈ e).Adj x y := by
    by_cases hle : Cardinal.mk C ≤ 2
    · exact h1 V C _ hle hnc'
    · exact h2 V C _ (not_le.1 hle) hnc'
  refine ⟨S, hne, hdisj, fun i => sec_connected E (S i) (hconn i), fun i j hij => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
  obtain ⟨e, he, hxe, hye⟩ := sec_adj E hxy
  exact ⟨e, he, ⟨x, hxe, hx⟩, ⟨y, hye, hy⟩⟩

end OMA.R_mo_413206_R1
