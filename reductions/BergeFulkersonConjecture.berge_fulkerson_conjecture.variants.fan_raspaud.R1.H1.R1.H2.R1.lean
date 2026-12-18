import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1.H2.R1 of step BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1.H2
-- Credit: @MBimrose

/-!
# Splitting the oddness-two, no-crossing case along its alternating path

The target asks for a Fan-Raspaud triple in a bridgeless cubic graph `G` with a perfect matching `N`
such that `G - N` has exactly two odd components and no edge of `N` joins those two components.

Both known attacks on this case start from an *alternating path* `Q` in the graph `N` together with
one colour class of an alternating colouring of the 2-factor `G - N`: an odd path whose end edges
are in `N`, whose two ends lie in the two odd components, and whose internal vertices lie on even
components.  Together with the parity of the two odd components and the absence of an `N`-edge
between them, such a path is forced to have odd length, so it is either at most three edges long or
at least five.  The two length ranges need different arguments, hence the split below.

* `H3` states the existence of that path (a parity and component-counting statement).
* `H1` states the conclusion for a path of at most three edges (a local switch of `N` along the path
  plus Plesnik's theorem).
* `H2` states the conclusion for a path of at least five edges, which is the oddness-two case of
  the sparse-intersection theorem of Macajova and Skoviera, Sparsely intersecting perfect
  matchings in cubic graphs, Combinatorica 34 (2014) 61-94.

`main` is the case distinction: take the path from `H3`, and since its length is odd either `H1` or
`H2` applies.  Each hypothesis is strictly weaker than the target: `H3` produces structure instead
of matchings, and `H1`, `H2` assume a path of prescribed length together with its vertex data, which
is not available for an arbitrary graph under the target's assumptions.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1

open SimpleGraph

/-- An walk whose edges alternate between `N` and its complement, starting in `N`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
    ∀ N : G.Subgraph, N.IsPerfectMatching →
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 →
      ¬ (∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk y) →
      ∀ {a b : V} (Q : G.Walk a b), a ≠ b → Q.IsPath →
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk a).supp.ncard →
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk b).supp.ncard →
        (G.deleteEdges N.edgeSet).connectedComponentMk a ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk b →
        (∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val)) →
        Q.length ≤ 3 →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
    ∀ N : G.Subgraph, N.IsPerfectMatching →
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 →
      ¬ (∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk y) →
      ∀ {a b : V} (Q : G.Walk a b), a ≠ b → Q.IsPath →
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk a).supp.ncard →
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk b).supp.ncard →
        (G.deleteEdges N.edgeSet).connectedComponentMk a ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk b →
        (∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val)) →
        5 ≤ Q.length →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
    ∀ N : G.Subgraph, N.IsPerfectMatching →
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 →
      ¬ (∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk y) →
      ∃ (a b : V) (Q : G.Walk a b), a ≠ b ∧ Q.IsPath ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk a).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk b).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk a ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk b ∧
        (∀ i : Fin Q.edges.length, (Q.edges.get i ∈ N.edgeSet ↔ Even i.val)) ∧
        Odd Q.length

/-- The two length ranges of an odd-length alternating path are exhaustive. -/
theorem main : H1 → H2 → H3 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ hcub hbr N hN htwo hnocross
  obtain ⟨a, b, Q, hne, hpath, hoa, hob, hne', halt, hodd⟩ :=
    h3 G hcub hbr N hN htwo hnocross
  by_cases hshort : Q.length ≤ 3
  · exact h1 G hcub hbr N hN htwo hnocross Q hne hpath hoa hob hne' halt hshort
  · have h4 : 4 ≤ Q.length := by omega
    obtain ⟨k, hk⟩ := hodd
    have hlong : 5 ≤ Q.length := by omega
    exact h2 G hcub hbr N hN htwo hnocross Q hne hpath hoa hob hne' halt hlong

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1_H2_R1
