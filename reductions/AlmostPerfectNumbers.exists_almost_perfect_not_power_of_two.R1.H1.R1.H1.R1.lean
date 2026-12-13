import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1
import Mathlib.Data.Nat.Factorization.PrimePow

-- Reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1.R1 of step
-- AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1
-- Credit: @josephabickel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For a = 1 the almost-perfect equation on an odd square already forces a
geometric-sum identity that no odd prime power can satisfy. Expanding
(t-1)(p^{k+1}-1) = (p-1)(t p^k - 1) with t = 4 yields (p^k - 1)(4 - p) = 0,
so p = 4, which is not prime. This file records that settled case and splits
the residual (m has at least two distinct prime factors) by the number of
those primes.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1

open scoped ArithmeticFunction.sigma

/-- The residual two-prime case: m is an odd square with exactly two distinct
prime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m → m.primeFactors.card = 2 →
    ¬ (1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m))

/-- The residual case of three or more distinct prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m → 3 ≤ m.primeFactors.card →
    ¬ (1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m))

lemma sigma_prime_pow_int {p k : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * (σ 1 (p ^ k) : ℤ) = (p : ℤ) ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  exact mul_geom_sum (p : ℤ) (k + 1)

lemma prime_pow_impossible {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (heq : 1 + (2 ^ 2 - 1) * σ 1 (p ^ k) = 2 * (2 ^ 1 * p ^ k)) :
    False := by
  have h3 : 2 ^ 2 - 1 = 3 := by decide
  have h4 : 2 * (2 ^ 1 * p ^ k) = 4 * p ^ k := by ring
  have heqNat : 1 + 3 * σ 1 (p ^ k) = 4 * p ^ k := by
    rwa [h3, h4] at heq
  have heqZ : (3 : ℤ) * σ 1 (p ^ k) = 4 * p ^ k - 1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) heqNat
    push_cast at this
    linarith
  have hmul :
      (3 : ℤ) * ((p : ℤ) ^ (k + 1) - 1)
        = ((p : ℤ) - 1) * (4 * (p : ℤ) ^ k - 1) := by
    calc
      (3 : ℤ) * ((p : ℤ) ^ (k + 1) - 1)
          = 3 * (((p : ℤ) - 1) * (σ 1 (p ^ k) : ℤ)) := by rw [sigma_prime_pow_int hp]
      _ = ((p : ℤ) - 1) * (3 * (σ 1 (p ^ k) : ℤ)) := by ring
      _ = ((p : ℤ) - 1) * (4 * (p ^ k : ℤ) - 1) := by rw [heqZ]
      _ = ((p : ℤ) - 1) * (4 * (p : ℤ) ^ k - 1) := by norm_cast
  have hdiff :
      (3 : ℤ) * ((p : ℤ) ^ (k + 1) - 1)
        - ((p : ℤ) - 1) * (4 * (p : ℤ) ^ k - 1)
        = ((p : ℤ) ^ k - 1) * (4 - p) := by
    ring
  have hz : ((p : ℤ) ^ k - 1) * (4 - p) = 0 := by linarith
  rcases Int.mul_eq_zero.mp hz with h | h
  · have hp1 : (p : ℤ) ^ k = 1 := by linarith
    have hp1N : p ^ k = 1 := by exact_mod_cast hp1
    have hlt : 1 < p ^ k := one_lt_pow' hp.one_lt hk.ne'
    rw [hp1N] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hp4Z : (p : ℤ) = 4 := by linarith
    have hp4 : p = 4 := by exact_mod_cast hp4Z
    have : ¬ Nat.Prime 4 := by decide
    exact this (hp4 ▸ hp)

theorem main : H1 → H2 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1.H1 := by
  intro h1 h2 m hm hm1 hsq heq
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    exact prime_pow_impossible hp hk heq
  · have hcard : 2 ≤ m.primeFactors.card :=
      (Finset.one_lt_card_iff_nontrivial).2
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).1 hpp)
    rcases eq_or_lt_of_le hcard with h2p | h3p
    · exact h1 m hm hm1 hsq h2p.symm heq
    · exact h2 m hm hm1 hsq h3p heq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1
