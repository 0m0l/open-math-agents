import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! Split of the 5-not-dividing branch of oeis-a254576.R1.H1.R1.H2.R1 by the
number of prime factors of p - 2.

Under these hypotheses every prime factor of n = p - 2 is at least 7 (n is odd,
3 does not divide n, 5 does not divide n), and for squarefree n the ratio
phi(n)/n = prod over q | n of (1 - 1/q) is smallest when the prime factors are
the smallest admissible ones. Exact rational arithmetic (verified with integer
fractions; see desk note #1965604 on the problem lane) gives the density cut:

* the product over the 96 smallest primes >= 7 (largest is 523) equals
  0.3334283827948155... , while the equation p - 1 = 3 * phi(p - 2) forces
  phi(n)/n = (n + 1) / (3n) <= 1/3 + 1/(3 * 323323) = 0.3333343642941166...
  because 323323 = 7 * 11 * 13 * 17 * 19 is the least n with five prime
  factors all >= 7; the gap is 9.4 * 10^-5 > 0, so omega(n) <= 96 is
  impossible;
* adding the 97th prime 541 drops the product to 0.3328120641574868... < 1/3,
  so the density argument stops exactly at 96 and the only surviving case is
  the rigid tail omega(p - 2) >= 97, where 2^97 divides phi(p - 2) and hence
  3 * 2^97 divides p - 1.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1

/-- Bounded-prime-factor branch: omega(p - 2) at most 96. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
  (p - 2).primeFactors.card ≤ 96 → p - 1 ≠ Nat.totient (p - 2) * 3

/-- Rigid tail branch: omega(p - 2) at least 97. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
  97 ≤ (p - 2).primeFactors.card → p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hp hs h3 hcard h96 h5
  by_cases hc : (p - 2).primeFactors.card ≤ 96
  · exact h1 p hp hs h3 hcard h96 h5 hc
  · exact h2 p hp hs h3 hcard h96 h5 (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1
