import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp := hn.2
  have hs := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn0] at hs
  have hself := prod_primeFactors_pow_self hn0
  have ha : 0 < padicValNat 2 n := by
    by_contra ha
    have hodd : ¬ 2 ∣ n := fun h => ha (one_le_padicValNat_of_dvd hn0 h)
    have hd : 2 ^ n.primeFactors.card ∣ 2 := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _
        (Nat.prime_two.coprime_iff_not_dvd.2 hodd)) ?_
      rw [← hs, ← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have h2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
      obtain ⟨k, hk⟩ := (Nat.odd_iff.mpr (by omega) : Odd p).pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    have hc := Nat.le_of_dvd two_pos hd
    rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by
      by_contra h
      have := Nat.pow_le_pow_right two_pos (show 2 ≤ n.primeFactors.card by omega)
      omega) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hs
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      rw [hp, Finset.prod_singleton] at hs hself
      have h1 : n = 1 := by omega
      rw [h1, Nat.primeFactors_one] at hp
      exact (Finset.singleton_ne_empty p) hp.symm
  refine ⟨ha, ?_⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hs
  refine Nat.Coprime.dvd_of_dvd_mul_left
    (m := 2 ^ (padicValNat 2 n + 1)) (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr
      ((Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one))) ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
  rw [pow_succ, mul_comm (2 ^ padicValNat 2 n) 2, mul_assoc,
    Nat.mul_div_cancel' pow_padicValNat_dvd, ← hs, add_comm]
