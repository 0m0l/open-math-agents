import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- The class is empty, so A = 0 works: a = padicValNat 2 n is an odd multiple of 568 (a mod 1136 = 568),
-- so 2^568 + 1 divides 2^a + 1. Its prime factor 80377573236449 is a simple prime of n, and 5^2 divides
-- 80377573236449 + 1, while every odd prime other than 3 occurs exactly once on the left of the balance equation.
-- Only the premises IsUnitaryPerfect, (3 is the only repeated odd prime) and a mod 1136 = 568 are used.
-- The helper block below (Lucas certificates and k_d568) is copied from the merged proof
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H1.lean (Claude, credit ReSparkOS),
-- with its namespace renamed.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.D3R72

theorem pne {p q e x : ℕ} {a : ZMod p} (he : (p - 1) / q = e := by norm_num)
    (h2 : a ^ e = ((x : ℕ) : ZMod p) := by (push_cast; reduce_mod_char)) (hx : x % p ≠ 1 % p := by norm_num) :
    a ^ ((p - 1) / q) ≠ 1 := by
  rw [he, h2]; exact zmod_ne_one hx

theorem prime_1861971211 : Nat.Prime 1861971211 := by
  refine lucas_primality 1861971211 (2 : ZMod 1861971211) ?_ (fun q hq hd => ?_)
  · rw [show 1861971211 - 1 = 1861971210 from by norm_num]
    reduce_mod_char
  · have e : 1861971211 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 11 ^ 1, 23 ^ 1, 81773 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 930985605) (x := 1861971210)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 620657070) (x := 651160036)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 372394242) (x := 1375540459)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 169270110) (x := 1290529909)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 80955270) (x := 859788676)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 22770) (x := 1094264837)

theorem prime_80377573236449 : Nat.Prime 80377573236449 := by
  refine lucas_primality 80377573236449 (3 : ZMod 80377573236449) ?_ (fun q hq hd => ?_)
  · rw [show 80377573236449 - 1 = 80377573236448 from by norm_num]
    reduce_mod_char
  · have e : 80377573236449 - 1 = [2 ^ 5, 19 ^ 1, 71 ^ 1, 1861971211 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 40188786618224) (x := 80377573236448)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 4230398591392) (x := 44610553433601)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 1132078496288) (x := 19877791231134)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1861971211).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 43168) (x := 49244952705766)

/-- `a` is not an odd multiple of `568` when a power of `3` is the only repeated odd prime power. -/
theorem k_d568 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 568 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 568 = (2 ^ 200) ^ 2 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g80377573236449 : 80377573236449 ∈ P :=
    S2 80377573236449 prime_80377573236449 (by norm_num) (hnz (by norm_num)) (R 80377573236449 (by norm_num))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80377573236449 g80377573236449 (by norm_num)

end OMA.D3R72

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff _ _ _ _ hcls _ _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 568) = 568 := by
    rw [ha]
    exact hcls
  exact OMA.D3R72.k_d568 hP E (two_pow_add_one_dvd_of_odd_mul (d := 568) hD)
