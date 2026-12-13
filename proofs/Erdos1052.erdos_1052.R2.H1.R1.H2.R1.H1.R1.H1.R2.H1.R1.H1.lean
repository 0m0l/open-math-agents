import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1
-- Credit: @weed1231
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod and
-- prod_primeFactors_pow_self of reduction Erdos1052.erdos_1052.R2 (credit: adammcarter).

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hself := prod_primeFactors_pow_self hn0
  -- n is even: otherwise every factor 1 + p^k is even, so n has at most one prime factor.
  have ha : 0 < padicValNat 2 n := by
    by_contra ha
    have hodd : Odd n := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 fun h => ha (one_le_padicValNat_of_dvd hn0 h))
    have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← Finset.prod_const, ← hprod]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        (odd_one.add_odd ((hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).pow)).two_dvd
    obtain h | h := Nat.lt_or_ge n.primeFactors.card 2
    · obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 (by omega : n.primeFactors.card ≤ 1)
      obtain hp | hp := Finset.subset_singleton_iff.1 hp <;> simp [hp] at hprod hself
      · omega
      · simp [show n = 1 by omega] at hp
    · have := (pow_dvd_pow 2 h).trans hdvd
      obtain ⟨m, hm⟩ := hodd
      omega
  -- The odd factor 1 + 2^a divides 2^(a+1) * (n / 2^a), hence n / 2^a.
  refine ⟨ha, (Nat.Coprime.pow_right (padicValNat 2 n + 1) (Nat.coprime_two_right.2
    (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_left
    ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩⟩
  rw [pow_succ, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd, ← Nat.factorization_def n Nat.prime_two,
    add_comm, Finset.mul_prod_erase _ (fun x => 1 + x ^ n.factorization x)
      (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩), hprod]
