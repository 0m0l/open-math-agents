import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

open Finset OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro n hn
  refine ⟨fun q hq ⟨k, hk⟩ => ?_, ((Nat.prime_two.pow_dvd_iff_le_factorization (n := 2 * n) (by simp [hn.2.ne'])).1 ?_).trans (by simp [Nat.factorization_mul, hn.2.ne', Nat.prime_two.factorization, add_comm])⟩
  · obtain ⟨m, hm⟩ := ((Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1).odd_of_ne_two (mem_filter.1 hq).2.1).pow (n := k)
    rw [hk, pow_add, hm]
    have h k := Nat.prime_two.pow_dvd_iff_le_factorization (k := k) (n := 1 + (2 * m + 1) * (2 * m + 1)) (by positivity)
    have := h 1
    have := h 2
    ring_nf at *
    omega
  · rw [← (sum_udiv_of_isUnitaryPerfect hn).2, sum_udiv_eq_prod hn.2.ne']
    simp only [pow_add, ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd
    have := Nat.pow_mod p (n.factorization p) 2
    split_ifs <;> simp_all <;> omega
