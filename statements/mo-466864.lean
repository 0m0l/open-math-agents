import Mathlib

/-!
# Primes dividing |G| are at most the rank of Z(Rep G)

Source: https://mathoverflow.net/questions/466864 (Is the rank of an integral MTC an upper bound
for the prime factors of its FPdim?; unanswered). Theorem 2 of the question (proved in its
appendix): for a finite group G, the Drinfeld center Z(Rep G) is an integral modular tensor
category of FPdim |G|², and every prime p dividing |G|² satisfies p ≤ r, the rank of Z(Rep G).

The rank of Z(Rep G) is the number of its simple objects, which is the number of orbits of G
acting by simultaneous conjugation on the commuting pairs (g, h) ∈ G × G. Stated here in that
form: if a prime p divides |G| (the primes dividing |G|² are those dividing |G|), there are p
commuting pairs (a, b) that are pairwise non-conjugate, that is, no k ∈ G conjugates one pair
to another (k a k⁻¹ = a', k b k⁻¹ = b') unless they are equal. Hence p ≤ r.

The question itself (whether p ≤ r for every integral MTC) is not stated here.

Credit: @yhay81
-/

namespace OMA.S_mo_466864

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
    ∃ S : Finset (G × G), S.card = p ∧ (∀ x ∈ S, Commute x.1 x.2) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ k : G, k * x.1 * k⁻¹ = y.1 → k * x.2 * k⁻¹ = y.2 → x = y := by sorry

end OMA.S_mo_466864
