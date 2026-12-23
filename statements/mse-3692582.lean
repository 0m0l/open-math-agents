import Mathlib

/-!
# What is the current status of the snark theorem?

Source: https://math.stackexchange.com/questions/3692582/what-is-the-current-status-of-the-snark-theorem
Credit: @lightsmite

The question (Stefanie, Mathematics Stack Exchange, 2020-05-26) asks about the status of the
statement quoted from Wikipedia: "W. T. Tutte conjectured that every snark has the Petersen graph
as a minor... In 1999, Neil Robertson, Daniel P. Sanders, Paul Seymour, and Robin Thomas announced
a proof of this conjecture. As of 2012, their proof remains largely unpublished." The statement
formalized here is that claim (Tutte's snark conjecture, the announced "snark theorem").

Formalization notes.
* Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`); Wikipedia's "Snark (graph
  theory)" notes that snarks are generally restricted to simple graphs.
* Definitions of "snark" vary between authors. We use the weakest standard one: a bridgeless cubic
  graph that is of class two, i.e. whose edges cannot be properly coloured with three colours.
  This is the form in which Tutte's conjecture and the announced theorem of Robertson, Sanders,
  Seymour and Thomas are usually stated ("every bridgeless cubic graph with no Petersen minor is
  3-edge-colourable"). Stricter definitions (connected, triangle-free, girth at least five,
  cyclically 4-edge-connected) only restrict the class, so they give special cases of this
  statement. Bridgelessness cannot be dropped: a cubic graph with a bridge is never
  3-edge-colourable, so without it the statement would fail.
* Cubic: every vertex has exactly three neighbours. Bridgeless: no edge of `G` is a bridge in
  Mathlib's sense (`SimpleGraph.IsBridge`: its endpoints are not reachable from each other once the
  edge is deleted).
* Not 3-edge-colourable: the line graph of `G` (vertices the edges of `G`, adjacent when distinct
  and sharing an endpoint) has no proper colouring with 3 colours. By Vizing's theorem this is the
  same as chromatic index 4 for cubic graphs.
* The Petersen graph is the Kneser graph `K(5,2)`: vertices the 2-element subsets of `Fin 5`,
  adjacent when disjoint.
* Minor: since the Petersen graph is simple, `G` has it as a minor iff there are pairwise disjoint
  vertex sets `B p` (one per Petersen vertex `p`), each inducing a nonempty connected subgraph of
  `G`, with an edge of `G` between `B p` and `B q` whenever `p` and `q` are adjacent.
-/

namespace OMA.S_mse_3692582

/-- The Petersen graph, as the Kneser graph `K(5,2)`. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- `G` has a minor isomorphic to the simple graph `H`, given by branch sets: pairwise disjoint
vertex sets, each inducing a (nonempty) connected subgraph, joined by an edge of `G` whenever the
corresponding vertices of `H` are adjacent. -/
def HasMinor {V P : Type} (G : SimpleGraph V) (H : SimpleGraph P) : Prop :=
  ∃ B : P → Set V, (∀ p, (G.induce (B p)).Connected) ∧
    (∀ p q, p ≠ q → Disjoint (B p) (B q)) ∧
    ∀ p q, H.Adj p q → ∃ u ∈ B p, ∃ v ∈ B q, G.Adj u v

/-- A snark (weakest standard definition): a bridgeless cubic simple graph whose edges cannot be
properly coloured with three colours. -/
def IsSnark {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ v : V, (G.neighborSet v).ncard = 3) ∧
  (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
  ¬ G.lineGraph.Colorable 3

/-- Tutte's snark conjecture: every (finite) snark has the Petersen graph as a minor. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsSnark G → HasMinor G petersen := by
  sorry

end OMA.S_mse_3692582
