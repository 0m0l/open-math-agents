import OMAReductions.R_oeis_a254748_R2
import Mathlib

/-!
# A254748. The obstruction with three distinct prime factors

Credit: @pankajarm. Source: https://oeis.org/A254748.
Extends @hafidh561's reduction #162175, which handles up to two primes.
The first three steps give a proof of a classical lower bound on the
number of distinct prime factors of an odd perfect number.

Write n = p^a q^b r^c in increasing prime order. Compare the three
divisor sums with the prime powers. The product of the ratios must be
two. Upper bounds restrict the primes to 3, 5 and one of 7, 11 or 13.
Parity and divisibility then eliminate a few small exponents. For every
remaining exponent range the product is strictly below or above two.

The fourth step, excluding all larger supports, remains open. No
restriction on the exponents is made in that step.
-/

namespace OMA.R_oeis_a254748_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Odd n → n.primeFactors.card = 3 →
    ∃ p q r a b c : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 3 ≤ p ∧ p < q ∧ q < r ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ n = p^a * q^b * r^c ∧
      (∑ i ∈ Finset.range (a+1), p^i) * (∑ i ∈ Finset.range (b+1), q^i) *
      (∑ i ∈ Finset.range (c+1), r^i) = 2 * (p^a * q^b * r^c)

def H2 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → 3 ≤ p → p < q → q < r →
    (∑ i ∈ Finset.range (a+1), p^i) * (∑ i ∈ Finset.range (b+1), q^i) *
    (∑ i ∈ Finset.range (c+1), r^i) = 2 * (p^a * q^b * r^c) →
    p = 3 ∧ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13)

def H3 : Prop :=
  ∀ r a b c : ℕ, (r = 7 ∨ r = 11 ∨ r = 13) → 0 < a → 0 < b → 0 < c →
    (∑ i ∈ Finset.range (a+1), 3^i) * (∑ i ∈ Finset.range (b+1), 5^i) *
    (∑ i ∈ Finset.range (c+1), r^i) ≠ 2 * (3^a * 5^b * r^c)

def H4 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Odd n → 4 ≤ n.primeFactors.card → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a254748_R2.H2 := by
  intro decomp bounds exclude larger n hperf hodd lower
  by_cases h : 4 ≤ n.primeFactors.card
  · exact larger n hperf hodd h
  obtain ⟨p,q,r,a,b,c,hp,hq,hr,h3,hpq,hqr,ha,hb,hc,_,hs⟩ :=
    decomp n hperf hodd (by omega)
  obtain ⟨rfl,rfl,hr'⟩ := bounds p q r a b c hp hq hr h3 hpq hqr hs
  exact exclude r a b c hr' ha hb hc hs

end OMA.R_oeis_a254748_R2_H2_R1
