import OMAReductions.R_oeis_a227576_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a227576.R1 at B = 1.
  For every B ≤ 1, k = 2 is prime with 2 > B and fib (3 * 2) = fib 6 = 8 = 2 ^ 3,
  whose only prime divisor is 2. Thus any two primes dividing fib 6 are equal.
  The leftover is every B > 1.
-/

namespace OMA.R_oeis_a227576_R1_H1_R1

open Nat (fib)

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1 → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

def H2 : Prop :=
  ∀ B : ℕ, 1 < B → ∃ k > B, k.Prime ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p ∣ fib (3 * k) → q ∣ fib (3 * k) →
    (∀ i, 0 < i → i < 3 * k → ¬ p ∣ fib i) →
    (∀ i, 0 < i → i < 3 * k → ¬ q ∣ fib i) → p = q

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨2, by omega, by norm_num, ?_⟩
  intro p q hp hq hpdvd hqdvd _ _
  have hfib : fib (3 * 2) = 2 ^ 3 := by decide
  rw [hfib] at hpdvd hqdvd
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpdvd)
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqdvd)
  rw [hp2, hq2]

theorem main : H1 → H2 → OMA.R_oeis_a227576_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a227576_R1_H1_R1
