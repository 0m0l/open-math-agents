/-
Core factorization follows the merged Apache-2.0 reduction:
https://github.com/lefttosolve2/open-math-agents/blob/6aa9652305db2d0190d0e6c2362086e15a3de9e0/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.lean
This proof is released under Apache-2.0.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3

open scoped BigOperators
open Nat Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H3 := by
  intro c a S hc ha hS heq
  classical
  have ha0 : a ≠ 0 := by omega
  have hcmod : c % 2 = 1 := odd_iff.mp hc
  have hc0 : c ≠ 0 := by omega
  have h2c : ¬ 2 ∣ c := by
    intro h
    have := mod_eq_zero_of_dvd h
    omega
  have hcval : c.factorization 2 = 0 := factorization_eq_zero_of_not_dvd h2c
  have hpow0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero hpow0 hc0
  have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left h2pow c
  have hp2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    exact (hS p hp).2 (h ▸ h2b)
  have hpodd : ∀ p ∈ S, Odd p := fun p hp =>
    (hS p hp).1.odd_of_ne_two (hp2 p hp)
  have hpzero : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hpval : ∀ p ∈ S, p.factorization 2 = 0 := by
    intro p hp
    apply factorization_eq_zero_of_not_dvd
    intro hd
    have hmod := odd_iff.mp (hpodd p hp)
    have := mod_eq_zero_of_dvd hd
    omega
  have hq2 : ∀ q ∈ c.primeFactors, q ≠ 2 := by
    intro q hq he
    exact h2c (he ▸ dvd_of_mem_primeFactors hq)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [primeFactors_mul hpow0 hc0,
      primeFactors_prime_pow ha0 prime_two]
    simp
  have h2not : 2 ∉ c.primeFactors := by
    intro h
    exact h2c (dvd_of_mem_primeFactors h)
  have hbval : (2 ^ a * c).factorization 2 = a := by
    rw [factorization_mul hpow0 hc0, Finsupp.add_apply,
      prime_two.factorization_pow, Finsupp.single_eq_same, hcval, add_zero]
  have hqval : ∀ q ∈ c.primeFactors,
      (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    simp [factorization_mul hpow0 hc0, prime_two.factorization_pow, hq2 q hq]
  have hseedval : (1 + 2 ^ a).factorization 2 = 0 := by
    apply factorization_eq_zero_of_not_dvd
    intro hd
    have hd' := mod_eq_zero_of_dvd hd
    have hpowmod := mod_eq_zero_of_dvd h2pow
    omega
  have huval :
      (∏ p ∈ (2 ^ a * c).primeFactors,
        (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 =
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    rw [factorization_prod_apply (fun _ _ => by omega), hpf,
      sum_insert h2not, hbval, hseedval, zero_add]
    apply sum_congr rfl
    intro q hq
    rw [hqval q hq]
  have hP0 : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr hpzero
  have hV0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hU0 : (∏ p ∈ (2 ^ a * c).primeFactors,
      (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hPval : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [factorization_prod_apply hpzero]
    exact sum_eq_zero hpval
  have hbalance := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [factorization_mul hU0 hV0, Finsupp.add_apply,
    huval, factorization_prod_apply (fun _ _ => by omega),
    factorization_mul (mul_ne_zero (by decide) hb0) hP0,
    Finsupp.add_apply, hPval,
    factorization_mul (by decide) hb0, Finsupp.add_apply, hbval,
    prime_two.factorization_self] at hbalance
  have heq2 : (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 := by
    omega
  refine ⟨heq2, ?_⟩
  have hSbound : S.card + (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S, (1 + p).factorization 2 := by
    have hterm : ∀ p ∈ S,
        1 + (if p % 4 = 3 then 1 else 0) ≤ (1 + p).factorization 2 := by
      intro p hp
      have hodd := odd_iff.mp (hpodd p hp)
      by_cases hm : p % 4 = 3
      · simp only [hm, if_true]
        apply (prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        norm_num
        exact dvd_of_mod_eq_zero (by omega)
      · simp only [hm, if_false, add_zero]
        apply (prime_two.dvd_iff_one_le_factorization (by omega)).mp
        exact dvd_of_mod_eq_zero (by omega)
    have h := sum_le_sum hterm
    simpa [sum_add_distrib, sum_boole] using h
  have hcBound : c.primeFactors.card ≤
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    calc
      c.primeFactors.card = ∑ _q ∈ c.primeFactors, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        apply (prime_two.dvd_iff_one_le_factorization (by omega)).mp
        have hodd : Odd q :=
          (prime_of_mem_primeFactors hq).odd_of_ne_two (hq2 q hq)
        have hpmod : (q ^ c.factorization q) % 2 = 1 := odd_iff.mp hodd.pow
        exact dvd_of_mod_eq_zero (by omega)
  omega
