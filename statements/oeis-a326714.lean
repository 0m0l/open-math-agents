import Mathlib

namespace OMA.S_oeis_a326714

/-- The number of injective labelings of H as an induced subgraph of G. -/
noncomputable def inducedCount {k m : ℕ}
    (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin m)) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin k ↪ Fin m =>
    ∀ i j : Fin k, H.Adj i j ↔ G.Adj (f i) (f j)).card

/-- Each labeled k-vertex pattern has probability 2^(-choose k 2) under
a uniformly chosen injection into the vertices of G. -/
def isKSymmetric {m : ℕ} (k : ℕ) (G : SimpleGraph (Fin m)) : Prop :=
  ∀ H : SimpleGraph (Fin k),
    inducedCount H G * 2 ^ k.choose 2 = m.descFactorial k

/-- OEIS A326714 conjectures that 2^(choose k 2 + v₂(k)) is the least order
of a k-symmetric graph among graphs with at least k vertices. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      IsLeast {m : ℕ | k ≤ m ∧ ∃ G : SimpleGraph (Fin m), isKSymmetric k G}
        (2 ^ (k.choose 2 + padicValNat 2 k)) := by
  sorry

end OMA.S_oeis_a326714
