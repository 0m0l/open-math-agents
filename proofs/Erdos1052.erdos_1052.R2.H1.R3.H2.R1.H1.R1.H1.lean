import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H1: the odd part of a unitary perfect number 2^a m has at most a + 1 primes (shorter proof).

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod h0.ne'] at hs
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).1 <| (Finset.prod_const 2 ▸
    Finset.prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.1 (add_comm 1 _ ▸
      ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).odd_of_ne_two
        (Finset.mem_filter.1 hp).2).pow.add_one)).trans
    ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans hs.dvd)
  rw [Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at this
  omega
