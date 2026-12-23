
-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3.R2.H3.R41.H3
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R3.H2.R14.H1)

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H3_R41
import Mathlib
open Nat Finset

-- Step Erdos1052.erdos_1052.R3.H2.R14.H1: who supplies the largest prime factor.
-- The balance equation (the unitary divisor sum is the product of 1 + p ^ a over the prime powers
-- p ^ a exactly dividing n, here 2 n; its derivation follows reduction Erdos1052.erdos_1052.R4) puts
-- the largest prime P of n into some factor 1 + q ^ a. For q = 2 this is the first alternative, and for
-- an odd q with a >= 2 the second. An odd q with a = 1 is impossible: P divides q + 1 <= P + 1, so
-- q + 1 = P, which would make the prime P even, hence P = 2 and q = 1.

namespace OMAStepE1052LargestPrime

theorem usig_mul_of_coprime {x y : ℕ} (hxy : Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (fun u hu v hv huv => hxy.mul_injOn_divisors hu hv huv),
    Finset.sum_product, Finset.sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hax := (mem_divisors.mp ha).1
  have hby := (mem_divisors.mp hb).1
  have e1 : Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (div_dvd_of_dvd hby)
  have e2 : Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (div_dvd_of_dvd hax)
  have key : Coprime (a * b) (x * y / (a * b)) ↔
      Coprime a (x / a) ∧ Coprime b (y / b) := by
    rw [← div_mul_div_comm hax hby, coprime_mul_iff_left, coprime_mul_iff_right,
      coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Coprime a (x / a) <;> by_cases h2 : Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

theorem usig_one : (∑ d ∈ (1 : ℕ).divisors, if Coprime d (1 / d) then d else 0) = 1 := by
  simp

theorem usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero hk
  rw [divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_range_succ, sum_range_succ']
  have hmid : ∀ i ∈ range j,
      (if Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [coprime_pow_left_iff (by omega), coprime_pow_right_iff (by omega), coprime_self]
    exact hp.one_lt.ne'
  rw [sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

theorem usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [prod_factorization_eq_prod_primeFactors]
  refine prod_congr rfl fun p hp => usig_prime_pow (prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [support_factorization]; exact hp)

theorem usig_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors, if Coprime d (n / d) then d else 0) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [mem_filter, mem_properDivisors, Erdos1052.properUnitaryDivisors,
      mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← insert_self_properDivisors hpos.ne', sum_insert self_notMem_properDivisors,
    ← sum_filter, hset, hs, Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

theorem balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← usig_eq_prod h.2.ne']
  exact usig_of_perfect h

theorem largest_prime (n P : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hP : P ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ P) :
    P ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r := by
  have hbal := balance_eq hn
  have hPp := prime_of_mem_primeFactors hP
  have hPn : P ∣ n := dvd_of_mem_primeFactors hP
  have hP2n : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbal]
    exact Dvd.dvd.mul_left hPn 2
  obtain ⟨q, hq, hPq⟩ := (Prime.dvd_finset_prod_iff hPp.prime _).mp hP2n
  by_cases hq2 : q = 2
  · left
    subst hq2
    rw [← factorization_def n prime_two, add_comm]
    exact hPq
  · by_cases he : 2 ≤ n.factorization q
    · exact Or.inr ⟨q, hq, hq2, he, hPq⟩
    · exfalso
      have hqp := prime_of_mem_primeFactors hq
      have hpos : 0 < n.factorization q :=
        hqp.factorization_pos_of_dvd hn.2.ne' (dvd_of_mem_primeFactors hq)
      have he1 : n.factorization q = 1 := by omega
      rw [he1, pow_one] at hPq
      have hqP := hmax q hq
      have hq2' := hqp.two_le
      have hqodd : q % 2 = 1 := odd_iff.mp (hqp.odd_of_ne_two hq2)
      obtain ⟨k, hk⟩ := hPq
      rcases k with _ | _ | k
      · omega
      · have hPeven : 2 ∣ P := by omega
        have h2P := (prime_dvd_prime_iff_eq prime_two hPp).mp hPeven
        omega
      · nlinarith

end OMAStepE1052LargestPrime

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H3_R41.H3 :=
  fun n P hn hP hmax => OMAStepE1052LargestPrime.largest_prime n P hn hP hmax
