import Mathlib

namespace OMA.S_mostar_index_odd_value_infinitely_often

open Classical in
noncomputable def closerCount {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ :=
  (Finset.univ.filter fun w : V => G.dist w u < G.dist w v).card

noncomputable def edgeImbalance {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ :=
  Int.natAbs ((closerCount G u v : ℤ) - (closerCount G v u : ℤ))

open Classical in
noncomputable def mostarIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨edgeImbalance G, fun u v => by
    unfold edgeImbalance
    rw [← neg_sub (closerCount G v u : ℤ) (closerCount G u v : ℤ), Int.natAbs_neg]⟩ e

theorem main :
    ∃ p : ℕ, Odd p ∧ 1 < p ∧
      ∃ (n : ℕ → ℕ) (G : ∀ k : ℕ, SimpleGraph (Fin (n k))),
        (∀ k : ℕ, (G k).Connected) ∧
        (∀ k : ℕ, mostarIndex (G k) = p) ∧
        (∀ i j : ℕ, i ≠ j → IsEmpty (G i ≃g G j)) := by
  sorry

end OMA.S_mostar_index_odd_value_infinitely_often
