import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1.H2 := by
  intro n hn hprod
  have hpos : 0 < n := by
    unfold Erdos1052.IsUnitaryPerfect at hn
    exact hn.2
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by omega
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    ring
  have hsum : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2
      = n.factorization 2 + 1 := by
    rw [← hfac, hprod, h2n]
  have hmem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hv : n.factorization 2 = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h2
    have hge : ∀ p ∈ n.primeFactors, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact h2 hp
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
      have hdvd : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (hne p hp)).mp hdvd
    have hcard : n.primeFactors.card ≤ 1 := by
      have h := Finset.card_nsmul_le_sum n.primeFactors
        (fun p => (1 + p ^ n.factorization p).factorization 2) 1 hge
      rw [hsum, hv, smul_eq_mul, mul_one] at h
      exact h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hnp := Nat.prod_primeFactors_pow_factorization hn0
      rw [hp, Finset.prod_singleton] at hnp
      rw [hp, Finset.prod_singleton] at hprod
      have hn1 : n = 1 := by omega
      rw [hn1, Nat.primeFactors_one] at hp
      exact Finset.singleton_ne_empty p hp.symm
  have ha : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hmem)
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨b, hb⟩ : ∃ b, n.factorization 2 = b + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hb, pow_succ]
    omega
  have hd1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hsplit : 2 * n = ordCompl[2] n * 2 ^ (n.factorization 2 + 1) := by
    have h := Nat.ordProj_mul_ordCompl_eq_self n 2
    calc 2 * n = 2 * (2 ^ n.factorization 2 * ordCompl[2] n) := by rw [h]
      _ = ordCompl[2] n * 2 ^ (n.factorization 2 + 1) := by ring
  rw [hsplit] at hd1
  have hc2 : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
    Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right (n.factorization 2 + 1) hc2
  rw [← Finset.add_sum_erase _ _ hmem, Nat.factorization_eq_zero_of_not_dvd hodd2,
    zero_add] at hsum
  exact ⟨hmem, hcop.dvd_of_dvd_mul_right hd1, hsum⟩
