import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro n hn
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hn0 : n ≠ 0 := hnpos.ne'
  have heven : 2 ∣ n := by
    by_contra hodd
    have hall : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hodd hpn
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have h1 : Odd (p ^ n.factorization p) := hpodd.pow
      exact (Odd.add_odd odd_one h1).two_dvd
    have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hsum]
      have := Finset.prod_dvd_prod_of_dvd (fun _ => (2:ℕ)) (fun p => 1 + p ^ n.factorization p) hall
      simpa using this
    have hcard : n.primeFactors.card ≤ 1 := by
      by_contra hc
      push_neg at hc
      obtain ⟨k, hk⟩ : ∃ k, n.primeFactors.card = k + 2 := ⟨n.primeFactors.card - 2, by omega⟩
      rw [hk] at hpow
      have h4 : 4 ∣ 2 ^ (k + 2) := ⟨2 ^ k, by ring⟩
      have := h4.trans hpow
      omega
    interval_cases h : n.primeFactors.card
    · rw [Finset.card_eq_zero] at h
      rw [h] at hsum
      simp at hsum
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
      have h1 := prod_primeFactors_pow_self hn0
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hf : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
      have hgt : 1 < p ^ n.factorization p := Nat.one_lt_pow hf.ne' hpp.one_lt
      rw [hp] at hsum h1
      simp at hsum h1
      omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn0⟩
  have ha : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 heven
  have hev : Even (2 ^ n.factorization 2) := (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩)
  have hodd1 : Odd (1 + 2 ^ n.factorization 2) := by
    rw [add_comm]; exact hev.add_one
  have hn2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hodd1) (even_iff_two_dvd.mpr h)
  have hmul : (1 + 2 ^ n.factorization 2) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hcop2 : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn2 |>.symm
  have hdn : (1 + 2 ^ n.factorization 2) ∣ n := hcop2.dvd_of_dvd_mul_left hmul
  have hcopa : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ n.factorization 2) := hcop2.pow_right _
  have hdiv : (1 + 2 ^ n.factorization 2) ∣ n / 2 ^ n.factorization 2 := by
    apply hcopa.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
    exact hdn
  refine ⟨hdiv, ?_⟩
  intro r hr hrd
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hn2 hrd
  exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrd.trans hdn, hn0⟩⟩
