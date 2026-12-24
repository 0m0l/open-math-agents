import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy
-- The step has 9 exactly dividing u (3 divides u, u is a square, 27 does not divide u).
-- So sigma(3^2) = 13 divides sigma(u).
-- Proved here (mod 13): if 13 does not divide u, then no prime factor p of u has p = 1 mod 13.
-- Such a p gives 13 | p - 1 | phi(u), and 13 | sigma(u) = u + phi(u) would give 13 | u.
-- Proved here (13-adic): if 13 divides u, the hypotheses on primes 1 mod 4 force
-- e = v13(u) = 0 mod 8, so e >= 8. Then 13^(e-1) divides u and phi(u), so 13^7 | sigma(u).
-- Left: 13 does not divide u and no prime factor is 1 mod 13 (H1);
-- 13 divides u and 13^7 divides sigma(u) (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

/-- 13 does not divide u, and no prime factor of u is 1 mod 13. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  ¬ 27 ∣ u →
  (u.primeFactors.filter (fun p => p % 3 = 1 ∧ u.factorization p % 3 = 2)).card ≤ 2 →
  (∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 9 ≠ 8) →
  ¬ 13 ∣ u → (∀ p ∈ u.primeFactors, p % 13 ≠ 1) →
  sigma 1 u ≠ u + u.totient

/-- 13 divides u, and 13^7 divides sigma(u). -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  ¬ 27 ∣ u →
  (u.primeFactors.filter (fun p => p % 3 = 1 ∧ u.factorization p % 3 = 2)).card ≤ 2 →
  (∀ p ∈ u.primeFactors, p % 3 = 1 → u.factorization p % 9 ≠ 8) →
  13 ∣ u → 13 ^ 7 ∣ sigma 1 u →
  sigma 1 u ≠ u + u.totient

lemma sig_prod' {u : ℕ} (hu : u ≠ 0) :
    sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
  rfl

lemma fact_even {u p : ℕ} (hsq : IsSquare u) : Even (u.factorization p) := by
  obtain ⟨k, rfl⟩ := hsq
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  rw [Nat.factorization_mul h.ne' h.ne']
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact ⟨_, rfl⟩

lemma fact3 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u) (h27 : ¬ 27 ∣ u) :
    u.factorization 3 = 2 := by
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hu h3
  have hlt : ¬ 3 ≤ u.factorization 3 := by
    intro h
    apply h27
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hu).mpr h
    simpa using this
  obtain ⟨r, hr⟩ := fact_even (p := 3) hsq
  omega

lemma thirteen_dvd {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u) (h27 : ¬ 27 ∣ u) :
    13 ∣ sigma 1 u := by
  have hmem : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu⟩
  rw [sig_prod' hu]
  have h := Finset.dvd_prod_of_mem (fun p => sigma 1 (p ^ u.factorization p)) hmem
  have e : sigma 1 (3 ^ u.factorization 3) = 13 := by
    rw [fact3 hu hsq h3 h27, sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [e] at h
  exact h

lemma no_one_mod13 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h3 : 3 ∣ u) (h27 : ¬ 27 ∣ u)
    (h13 : ¬ 13 ∣ u) (heq : sigma 1 u = u + u.totient) :
    ∀ p ∈ u.primeFactors, p % 13 ≠ 1 := by
  intro p hp hp1
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime hpr] at ht
  have h13p : 13 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by have := hpr.two_le; omega)
  have h13t : 13 ∣ u.totient := dvd_trans h13p ht
  have hs := thirteen_dvd hu hsq h3 h27
  rw [heq] at hs
  exact h13 ((Nat.dvd_add_left h13t).mp hs)

lemma fact13 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (h13 : 13 ∣ u)
    (hk : ∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2)
    (hj : ∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
      (p % 4 = 1 ∧ u.factorization p % 8 = 4))) :
    8 ≤ u.factorization 13 := by
  have p13 : Nat.Prime 13 := by norm_num
  have hmem : 13 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨p13, h13, hu⟩
  have hpos := Nat.Prime.factorization_pos_of_dvd p13 hu h13
  have a := hk 13 hmem (by norm_num)
  have b := hj 13 hmem
  obtain ⟨r, hr⟩ := fact_even (p := 13) hsq
  have b' : u.factorization 13 % 8 ≠ 4 := fun h => b (Or.inr ⟨by norm_num, h⟩)
  omega

lemma pow13_dvd {u : ℕ} (h8 : 8 ≤ u.factorization 13) :
    13 ^ 7 ∣ u + u.totient := by
  have p13 : Nat.Prime 13 := by norm_num
  have hd : 13 ^ u.factorization 13 ∣ u := Nat.ordProj_dvd u 13
  have h1 : 13 ^ 7 ∣ u := dvd_trans (pow_dvd_pow 13 (by omega)) hd
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow p13 (by omega)] at ht
  have h2 : 13 ^ 7 ∣ u.totient :=
    dvd_trans (Dvd.dvd.mul_right (pow_dvd_pow 13 (by omega)) _) ht
  exact dvd_add h1 h2

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 hcard h8
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  by_cases h13 : 13 ∣ u
  · intro heq
    have hd := pow13_dvd (fact13 hu0 hsq h13 hk hj)
    rw [← heq] at hd
    exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 hcard h8 h13 hd heq
  · intro heq
    exact h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 hcard h8 h13
      (no_one_mod13 hu0 hsq h3 h27 h13 heq) heq

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
