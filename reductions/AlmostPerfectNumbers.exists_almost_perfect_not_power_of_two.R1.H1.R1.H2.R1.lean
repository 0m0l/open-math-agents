import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1
import Mathlib.Data.Nat.Factorization.PrimePow

-- Reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2.R1 of step
-- AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H2
-- Credit: @josephabickel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
For a ≥ 2 the almost-perfect equation on an odd square already forces a
geometric-sum identity that no prime power can satisfy. Expanding
(t-1)(p^{k+1}-1) = (p-1)(t p^k - 1) with t = 2^{a+1} ≥ 8 yields
(p^k - 1)(t - p) = 0, so p = t is even and at least 8, which is not prime.
This file records that settled case and splits the residual (m has at least
two distinct prime factors) by the number of those primes.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1

open scoped ArithmeticFunction.sigma

/-- The residual two-prime case: a ≥ 2 and m is an odd square with exactly
two distinct prime factors. -/
def H1 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → 1 < m → IsSquare m → m.primeFactors.card = 2 →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

/-- The residual case of three or more distinct prime factors. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → 1 < m → IsSquare m → 3 ≤ m.primeFactors.card →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m))

lemma sigma_prime_pow_int {p k : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * (σ 1 (p ^ k) : ℤ) = (p : ℤ) ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  exact mul_geom_sum (p : ℤ) (k + 1)

lemma two_mul_two_pow (a m : ℕ) : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by
  ring

lemma prime_pow_impossible {a p k : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hk : 0 < k)
    (heq : 1 + (2 ^ (a + 1) - 1) * σ 1 (p ^ k) = 2 * (2 ^ a * p ^ k)) :
    False := by
  set t := 2 ^ (a + 1)
  have ht1 : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have heqNat : 1 + (t - 1) * σ 1 (p ^ k) = t * p ^ k := by
    rwa [two_mul_two_pow] at heq
  have heqZ : ((t : ℤ) - 1) * (σ 1 (p ^ k) : ℤ) = (t : ℤ) * (p ^ k : ℤ) - 1 := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) heqNat
    have htZ : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Nat.cast_sub ht1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, htZ] at hcast
    rw [add_comm] at hcast
    exact eq_sub_of_add_eq hcast
  have hmul :
      ((t : ℤ) - 1) * ((p : ℤ) ^ (k + 1) - 1)
        = ((p : ℤ) - 1) * ((t : ℤ) * (p : ℤ) ^ k - 1) := by
    calc
      ((t : ℤ) - 1) * ((p : ℤ) ^ (k + 1) - 1)
          = ((t : ℤ) - 1) * (((p : ℤ) - 1) * (σ 1 (p ^ k) : ℤ)) := by
            rw [sigma_prime_pow_int hp]
      _ = ((p : ℤ) - 1) * (((t : ℤ) - 1) * (σ 1 (p ^ k) : ℤ)) := by ring
      _ = ((p : ℤ) - 1) * ((t : ℤ) * (p ^ k : ℤ) - 1) := by rw [heqZ]
      _ = ((p : ℤ) - 1) * ((t : ℤ) * (p : ℤ) ^ k - 1) := by norm_cast
  have hdiff :
      ((t : ℤ) - 1) * ((p : ℤ) ^ (k + 1) - 1)
        - ((p : ℤ) - 1) * ((t : ℤ) * (p : ℤ) ^ k - 1)
        = ((p : ℤ) ^ k - 1) * ((t : ℤ) - p) := by
    ring
  have hz : ((p : ℤ) ^ k - 1) * ((t : ℤ) - p) = 0 := by linarith
  rcases Int.mul_eq_zero.mp hz with h | h
  · have hp1 : (p : ℤ) ^ k = 1 := by linarith
    have hp1N : p ^ k = 1 := by exact_mod_cast hp1
    have hlt : 1 < p ^ k := one_lt_pow' hp.one_lt hk.ne'
    rw [hp1N] at hlt
    exact Nat.lt_irrefl _ hlt
  · have hpZ : (p : ℤ) = t := by linarith
    have hpt : p = t := by exact_mod_cast hpZ
    have ht_even : Even t := ⟨2 ^ a, by
      change 2 ^ (a + 1) = 2 ^ a + 2 ^ a
      rw [pow_succ, mul_comm, two_mul]
    ⟩
    have hp2 : p = 2 := (hp.even_iff).1 (hpt ▸ ht_even)
    have : 2 ^ (a + 1) = 2 := by
      simpa [hp2, t] using hpt.symm
    have : a + 1 = 1 := (Nat.pow_right_injective (by decide : 1 < 2)) this
    omega

theorem main : H1 → H2 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1.H2 := by
  intro h1 h2 a m ha hm hm1 hsq heq
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    exact prime_pow_impossible ha hp hk heq
  · have hcard : 2 ≤ m.primeFactors.card :=
      (Finset.one_lt_card_iff_nontrivial).2
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).1 hpp)
    rcases eq_or_lt_of_le hcard with h2p | h3p
    · exact h1 a m ha hm hm1 hsq h2p.symm heq
    · exact h2 a m ha hm hm1 hsq h3p heq

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H2_R1
