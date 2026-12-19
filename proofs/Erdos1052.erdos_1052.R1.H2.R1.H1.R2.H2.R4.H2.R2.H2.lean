import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H2 := by
  intro n z a e hn S hS hz ha he w
  obtain ⟨hzp, hz2, hzn⟩ := (hS z).mp hz
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z two_ne_zero).trans hzn, hn0⟩
  have he2 : 2 ≤ e := by
    rw [← he]; exact (hzp.pow_dvd_iff_le_factorization hn0).mp hzn
  have ha1 : 1 ≤ a := by
    by_contra hcon
    have ha0 : a = 0 := by omega
    have h2not : 2 ∉ n.primeFactors := by
      intro h2
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp (by simpa using Nat.dvd_of_mem_primeFactors h2 : 2 ^ 1 ∣ n)
      omega
    have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp h; exact h2not (h ▸ hp)
    rw [hfilt] at hcard
    have hv : padicValNat 2 n = a := by
      rw [← ha, Nat.factorization_def n Nat.prime_two]
    rw [hv, ha0] at hcard
    have hsing : n.primeFactors = {z} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hzmem, ?_⟩
      intro x hx
      exact Finset.card_le_one.mp hcard x hx z hzmem
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [hsing, Finset.prod_singleton] at h1 hprod
    rw [h1] at hprod
    have : 2 ≤ z ^ n.factorization z := by
      calc 2 ≤ z := hzp.two_le
        _ = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ n.factorization z := Nat.pow_le_pow_right hzp.pos (by omega)
    rw [h1] at this
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by omega : 1 ≤ n.factorization 2)
    simpa using this
  have hwd : w ∣ 2 * n := by
    rw [← hprod]
    have hz' : z ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hz2, hzmem⟩
    rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ hz']
    have : w = (1 + 2 ^ n.factorization 2) * (1 + z ^ n.factorization z) := by
      simp only [w]; rw [ha, he]; ring
    rw [this]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  refine ⟨ha1, he2, hwd, ?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hz
  · obtain ⟨hqm, hq2, hqw⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_left 2
    exact (hS q).mpr ⟨hqp, hq2, hcop.dvd_of_dvd_mul_left (hqw.trans hwd)⟩
