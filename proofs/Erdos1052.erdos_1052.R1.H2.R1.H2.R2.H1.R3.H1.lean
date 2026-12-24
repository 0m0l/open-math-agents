import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R3.H1

Since `3` is not in `S`, `n.factorization 3 = 1`, so `1 + 3 = 4` divides `2 * n` and `n` is even;
hence `4 ≤ padicValNat 2 n`. Split the rational abundancy product at `2` and `3`, and bound the
remaining odd product below by `24 / 17`.

Credit: @DPS0340
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3.H1 := by
  intro n hn h4a h3n S hS hS128
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3n, hn0⟩
  have hf3 : n.factorization 3 = 1 := by
    have := Nat.prime_three.factorization_pos_of_dvd hn0 h3n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn0).not.1 fun h =>
      absurd (hS128 3 ((hS 3).2 ⟨Nat.prime_three, by decide, h⟩)) (by decide)
    omega
  have h4 := dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3m
  rw [prod_eq_two_mul hn, hf3] at h4
  have h2 : 2 ∣ n := by norm_num at h4; omega
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha4 : 4 ≤ padicValNat 2 n := Nat.le_of_dvd (one_le_padicValNat_of_dvd hn0 h2) h4a
  have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hr : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    rw [← mul_div_cancel_right₀ (2 : ℚ) (Nat.cast_ne_zero.2 hn0), ← hnum, ← hden, ← prod_div_distrib]
    exact prod_congr rfl fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      rw [add_div, div_self (by positivity), one_div, add_comm]
  rw [← mul_prod_erase _ _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hn0⟩),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨by decide, h3m⟩)] at hr
  norm_num [hf2, hf3] at hr
  have h2le := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 4) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha4)
  norm_num at h2le
  have hR : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    prod_nonneg fun _ _ => by positivity
  exact ⟨ha4, hf3, by linear_combination hr, by nlinarith⟩
