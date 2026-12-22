import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R12.H1.R2.H1.R1.H1: 3^k divides the product of (1 + p), k the number
-- of p in S with 3 | 1 + p, so 3^k divides c * (product of S) (3 is coprime to 2 * 2^a); the product of
-- distinct primes has 3-adic valuation at most 1.

namespace OMA.Step_E1052_R2H2R12H1R2H1R1H1

theorem sq_not_dvd_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {r : ℕ} (hr : r.Prime) :
    ¬ r ^ 2 ∣ ∏ q ∈ S, q := by
  intro h
  have h1 : r ∣ ∏ q ∈ S, q := (dvd_pow_self r two_ne_zero).trans h
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff hr.prime (fun q => q)).mp h1
  have hrq' : r = q := (Nat.prime_dvd_prime_iff_eq hr (hS q hq)).mp hrq
  have hrS : r ∈ S := by rw [hrq']; exact hq
  rw [← Finset.mul_prod_erase S (fun q => q) hrS, pow_two] at h
  have h2 : r ∣ ∏ q ∈ S.erase r, q := (mul_dvd_mul_iff_left hr.ne_zero).mp h
  obtain ⟨q', hq', hrq2⟩ := (Prime.dvd_finset_prod_iff hr.prime (fun q => q)).mp h2
  have h3 : r = q' := (Nat.prime_dvd_prime_iff_eq hr (hS q' (Finset.mem_of_mem_erase hq'))).mp hrq2
  exact (Finset.ne_of_mem_erase hq') h3.symm

end OMA.Step_E1052_R2H2R12H1R2H1R1H1

open OMA.Step_E1052_R2H2R12H1R2H1R1H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1.H1 := by
  show ∀ (c a : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ (2 * (2^a*c)) * ∏ p ∈ S, p →
    (S.filter fun p => 3 ∣ 1+p).card ≤ c.factorization 3 + 1
  intro c a S hc hS hd
  have h3F : 3 ^ (S.filter fun p => 3 ∣ 1+p).card ∣ ∏ p ∈ S, (1+p) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hP0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have h1 : 3 ^ (S.filter fun p => 3 ∣ 1+p).card ∣ (2 * 2^a) * (c * ∏ p ∈ S, p) := by
    have e : (2 * (2^a*c)) * ∏ p ∈ S, p = (2 * 2^a) * (c * ∏ p ∈ S, p) := by ring
    rw [← e]; exact h3F.trans hd
  have hcop : Nat.Coprime (3 ^ (S.filter fun p => 3 ∣ 1+p).card) (2 * 2^a) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.pow_right _ (by norm_num)))
  have h2 := hcop.dvd_of_dvd_mul_left h1
  have hne : c * ∏ p ∈ S, p ≠ 0 := mul_ne_zero hc.ne' hP0
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne, Nat.factorization_mul hc.ne' hP0,
    Finsupp.add_apply] at h2
  have hsq := sq_not_dvd_prod_primes hS Nat.prime_three
  have hle : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    by_contra h
    exact hsq ((Nat.prime_three.pow_dvd_iff_le_factorization hP0).mpr (by omega))
  omega
