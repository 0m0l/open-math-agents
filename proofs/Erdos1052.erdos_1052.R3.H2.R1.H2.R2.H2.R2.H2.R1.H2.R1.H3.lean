import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H3 := by
  intro n hn hsum
  have key : ∀ p ∈ n.primeFactors.erase 2,
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    have hne : 1 + p ^ n.factorization p ≠ 0 := by positivity
    have hpo : Odd (p ^ n.factorization p) := hodd.pow
    have h2 : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := hpo
      omega
    have h1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (show 2 ^ 1 ∣ 1 + p ^ n.factorization p by simpa using h2)
      simpa using this
    split_ifs with h
    · obtain ⟨h3, he⟩ := h
      have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨m, hm⟩ := he
        have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h3]
        have hm2 : (p ^ 2) ^ m % 4 = 1 := by
          rw [Nat.pow_mod, hsq]; simp
        have hfin : p ^ n.factorization p % 4 = 3 := by
          rw [hm, pow_succ, pow_mul, Nat.mul_mod, hm2, h3]
        apply Nat.dvd_of_mod_eq_zero
        omega
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
      omega
    · omega
  have hc : (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card =
      ∑ p ∈ n.primeFactors.erase 2,
        (1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0)) := by
    rw [Finset.sum_add_distrib, Finset.card_filter]
    simp
  rw [hc, ← hsum]
  exact Finset.sum_le_sum key
