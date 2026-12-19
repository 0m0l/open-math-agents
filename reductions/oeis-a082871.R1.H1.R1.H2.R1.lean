import OMAReductions.R_oeis_a082871_R1_H1_R1
import Mathlib

-- Reduction oeis-a082871.R1.H1.R1.H2.R1 of step oeis-a082871.R1.H1.R1.H2
-- Credit: @josephabickel

/-!
# Composite Brocard successors, split by the shape of n+1

The assigned step asks, for n > 7 with n+1 composite, that if every Wilson-type
gap residue at a prime n+d+1 is a square of the indicated shape, then 1+n!
has a prime factor of odd multiplicity above n.

The two composite shapes of n+1 are genuinely different: a prime power
q^k (k ≥ 2) has a single prime to work with, while a product of at least two
distinct primes has a richer factor set for the odd-multiplicity search. H1
is the prime-power case. H2 is the case of at least two distinct prime
factors.
-/

namespace OMA.R_oeis_a082871_R1_H1_R1_H2_R1

/-- The claim when n+1 is a prime power. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → ¬ (n + 1).Prime → IsPrimePow (n + 1) →
    (∀ d : ℕ, d < n → (n + d + 1).Prime →
      let D := (-1 : ZMod (n + d + 1)) ^ d * (d.factorial : ZMod (n + d + 1))
      IsSquare (D * (D - 1))) →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ Odd ((1 + n.factorial).factorization q)

/-- The claim when n+1 has at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → ¬ (n + 1).Prime → 2 ≤ (n + 1).primeFactors.card →
    (∀ d : ℕ, d < n → (n + d + 1).Prime →
      let D := (-1 : ZMod (n + d + 1)) ^ d * (d.factorial : ZMod (n + d + 1))
      IsSquare (D * (D - 1))) →
    ∃ q : ℕ, q.Prime ∧ n < q ∧ Odd ((1 + n.factorial).factorization q)

lemma two_le_card_of_not_prime_pow {n : ℕ} (h1 : 1 < n) (hpp : ¬ IsPrimePow n) :
    2 ≤ n.primeFactors.card := by
  have : n.primeFactors.Nontrivial :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hpp
  exact Finset.one_lt_card_iff_nontrivial.mpr this

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H1_R1.H2 := by
  intro hpwr hcomp n hn hnp hsq
  by_cases hpp : IsPrimePow (n + 1)
  · exact hpwr n hn hnp hpp hsq
  · exact hcomp n hn hnp (two_le_card_of_not_prime_pow (by omega) hpp) hsq

end OMA.R_oeis_a082871_R1_H1_R1_H2_R1
