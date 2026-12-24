import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2

/-! WOWII 199, leaf of the branch independence number at least connectivity plus three: split off the
graphs with no induced disjoint union of an edge and a three-vertex path, which include all split
graphs and all 2K2-free graphs.

`H1` is that class. A Lean proof of it is ready and is filed as a step proof once this merges.
`H2` is the rest: graphs that do contain such an induced subgraph. `H2` is open and carries the
general difficulty of the parent step. -/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2_H2_R1

open SimpleGraph

/-- (K2 ∪ P3)-free graphs: no edge a b beside an induced path x y z with no edge between them. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 3 ≤ vertexConnectivity G →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ a b x y z : V,
      a ≠ b → a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → x ≠ y → x ≠ z → y ≠ z →
      G.Adj a b → G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ¬ G.Adj a x → ¬ G.Adj a y → ¬ G.Adj a z → ¬ G.Adj b x → ¬ G.Adj b y → ¬ G.Adj b z → False) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The remaining graphs: those with an induced disjoint union of an edge and a three-vertex path. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 3 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    (∃ a b x y z : V,
      a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj a b ∧ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      ¬ G.Adj a x ∧ ¬ G.Adj a y ∧ ¬ G.Adj a z ∧ ¬ G.Adj b x ∧ ¬ G.Adj b y ∧ ¬ G.Adj b z) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 V _ _ G hc hcc hk ha ht htough
  by_cases h : ∃ a b x y z : V,
      a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.Adj a b ∧ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      ¬ G.Adj a x ∧ ¬ G.Adj a y ∧ ¬ G.Adj a z ∧ ¬ G.Adj b x ∧ ¬ G.Adj b y ∧ ¬ G.Adj b z
  · exact h2 G hc hcc hk ha ht htough h
  · refine h1 G hc hk ht ?_
    intro a b x y z n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 e1 e2 e3 f1 f2 f3 f4 f5 f6 f7
    exact h ⟨a, b, x, y, z, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, e1, e2, e3, f1, f2, f3, f4, f5, f6, f7⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2_H2_R1
