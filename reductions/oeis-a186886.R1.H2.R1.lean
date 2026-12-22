import OMAReductions.R_oeis_a186886_R1

/-!
Separate the proposed irreducibility from the sharp universal lower bound.
The lower bound is the observation of Antti Karttunen in OEIS A186886,
using the exclusion of nontrivial multiples of two and three in A186891.
Original statement: Sudharsan Rajendiran. Parent reduction: @Ciphore.
The irreducibility assertion H1 remains open.
-/

namespace OMA.R_oeis_a186886_R1_H2_R1
open OMA.S_oeis_a186886 Finset

private lemma prime_product_card (n : ℕ) :
    (∏ i ∈ range n, Nat.nth Nat.Prime (i+2)).primeFactors.card = n := by
  let f : ℕ → ℕ := fun i => Nat.nth Nat.Prime (i+2)
  have hf : Function.Injective f := by
    intro i j h
    have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have he : (∏ i ∈ range n, f i) = ∏ p ∈ (range n).image f, p :=
    (prod_image (f := fun p : ℕ => p) (s := range n) (fun _ _ _ _ h => hf h)).symm
  change (∏ i ∈ range n, f i).primeFactors.card = n
  rw [he, Nat.primeFactors_prod]
  · rw [card_image_of_injective _ hf, card_range]
  · intro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    exact Nat.prime_nth_prime _

def H1 : Prop := ∀ n : ℕ, 5 ≤ n →
  Irreducible (B (∏ i ∈ range n, Nat.nth Nat.Prime (i+2)))

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k ∈ S n,
  (∏ i ∈ range n, Nat.nth Nat.Prime (i+2)) ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a186886_R1.H2 := by
  intro h1 h2 n hn
  refine ⟨⟨prime_product_card n, h1 n hn⟩, ?_⟩
  exact h2 n (by omega)

end OMA.R_oeis_a186886_R1_H2_R1
