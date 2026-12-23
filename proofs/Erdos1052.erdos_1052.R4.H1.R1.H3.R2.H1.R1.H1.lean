import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 := by
  intro n a hn ha hna
  by_contra hcon
  push_neg at hcon
  apply hna
  set S := n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r) with hS
  set Q := ∏ r ∈ n.primeFactors.filter (fun r => ¬ (r = 2 ∨ 2 ≤ n.factorization r)),
      r ^ n.factorization r with hQ
  have hprod : (∏ r ∈ S, r ^ n.factorization r) * Q = n := by
    have := Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun r => r = 2 ∨ 2 ≤ n.factorization r) (fun r => r ^ n.factorization r)
    have e : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hn
    exact this.trans e
  have hcop : Nat.Coprime a Q := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hrm, hrn⟩ := Finset.mem_filter.mp hr
    push_neg at hrn
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrm)
    have h1 : n.factorization r = 1 := by omega
    have := hcon r hrm hrn.1 h1
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd hrp).mpr this).symm
  have h2 : a ∣ 2 * (∏ r ∈ S, r ^ n.factorization r) * Q := by
    rw [mul_assoc, hprod]
    exact ha
  exact hcop.dvd_of_dvd_mul_right h2
