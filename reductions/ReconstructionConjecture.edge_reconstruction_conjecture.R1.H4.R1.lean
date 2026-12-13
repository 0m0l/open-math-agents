import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4.R1 of step ReconstructionConjecture.edge_reconstruction_conjecture.R1.H4
-- Credit: @AssamTx

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1

open SimpleGraph ReconstructionConjecture

-- If no neighbor of v has a degree one higher than a degree occurring in G,
-- deleting v gives every neighbor a degree absent from the original graph.
-- The original degree multiset and the degree of v are visible in the deck.
def H1 : Prop := ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
  3 ≤ Fintype.card V → Hypomorphic G H →
  (∃ v : V, ∀ u w : V, G.Adj v u →
    (G.neighborSet u).ncard ≠ (G.neighborSet w).ncard + 1) →
  Nonempty (G ≃g H)

-- Every vertex in the remaining class has an adjacent vertex whose degree
-- can be confused with a different degree after deletion.
def H2 : Prop := ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
  4 ≤ Fintype.card V → 4 ≤ G.edgeSet.ncard →
  G.edgeSet.ncard < 1000 * Fintype.card V →
  2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
  G.Connected →
  (∀ v : V, ∃ u w : V, G.Adj v u ∧
    (G.neighborSet u).ncard = (G.neighborSet w).ncard + 1) →
  EdgeHypomorphic G H → Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1.H4 := by
  classical
  intro h1 h2 V _ G H hn hm hs hf hc _ _ he hv
  by_cases h : ∃ v : V, ∀ u w : V, G.Adj v u →
      (G.neighborSet u).ncard ≠ (G.neighborSet w).ncard + 1
  · exact h1 G H (by omega) hv h
  · push_neg at h
    exact h2 G H hn hm hs hf hc h he hv

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R1_H4_R1
