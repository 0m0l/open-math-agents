import Mathlib.Data.Finset.Card

/-!
# Pure price of stability in directed public goods games

Source: https://arxiv.org/abs/2511.11475, Sections 2, 3 and 5, Conjecture 1
Catalogue: https://lefttosolve.com/p/pure-price-of-stability-capacitated-directed-public-goods
Credit: @EugeneDraitsev

Label a finite nonempty digraph by Fin n. The function D lists out-neighbors,
with no loops and no repetitions. A buyer must nominate exactly the smaller
of k and its out-degree, including all its out-neighbors if it has fewer than k.
For an equilibrium, nobody who is nominated may be a buyer.

We state the equivalent universal inequality from the catalogue. Given some
pure equilibrium, every buyer set B has a pure equilibrium of size at most
k times the size of B. Taking a minimum buyer set gives pn_k(D) ≤ k b_k(D).
Conversely an equilibrium attaining pn_k(D) then works for every B. The
matching lower bound on the supremum is Theorem 8 of the source.
-/
namespace OMA.S_pure_price_of_stability_capacitated_directed_public_goods

def Legal {n : ℕ} (k : ℕ) (D : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (L : Fin n → Finset (Fin n)) : Prop :=
  ∀ i ∈ S, L i ⊆ D i ∧ (L i).card = min k (D i).card

def Buyer {n : ℕ} (k : ℕ) (D : Fin n → Finset (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∃ L, Legal k D B L ∧ ∀ v, v ∉ B → ∃ i ∈ B, v ∈ L i

def PureNash {n : ℕ} (k : ℕ) (D : Fin n → Finset (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ L, Legal k D S L ∧ ∀ v, v ∉ S ↔ ∃ i ∈ S, v ∈ L i

theorem main : ∀ n k : ℕ, 1 ≤ n → 2 ≤ k →
    ∀ D : Fin n → Finset (Fin n), (∀ i, i ∉ D i) →
    (∃ S, PureNash k D S) → ∀ B, Buyer k D B →
    ∃ T, PureNash k D T ∧ T.card ≤ k * B.card := by
  sorry

end OMA.S_pure_price_of_stability_capacitated_directed_public_goods
