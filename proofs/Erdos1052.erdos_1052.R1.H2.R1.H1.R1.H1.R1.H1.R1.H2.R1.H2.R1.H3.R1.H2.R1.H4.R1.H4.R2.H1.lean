import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2
import Mathlib
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1
-- Credit: @ReSparkOS
--
-- The step says: a = padicValNat 2 n is bounded for unitary perfect n whose only repeated odd prime
-- is 3, when a = 8k mod 16k for one of k = 433, 461, 661.
-- This reduction splits it into its classes, one hypothesis per k (a an odd multiple of 3464, 3688, 5288).
-- In the class of k, 2^(8k) + 1 divides 2^a + 1, and each class has its own obstruction, which uses
-- only prime factors of 2^(8k) + 1 (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 433): forced primes 1013 <- 4055443429141441 (prime factor of 2^3464 + 1); contradiction: 13 ^ 2 divides 1013 + 1.
--   H(k = 461): forced primes 199 <- 397 <- 2047164423306703777 (prime factor of 2^3688 + 1); contradiction: 5 ^ 2 divides 199 + 1.
--   H(k = 661): forced primes 97 <- 193 <- 1426322779259222165921 (prime factor of 2^5288 + 1); contradiction: 7 ^ 2 divides 97 + 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3464 mod 6928. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 6928 = 3464 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3688 mod 7376. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 7376 = 3688 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 5288 mod 10576. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 10576 = 5288 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨A1 + A2 + A3, fun n x0 x1 ⟨k, hk, hc⟩ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · have := h1 n x0 x1 (by omega)
    omega
  · have := h2 n x0 x1 (by omega)
    omega
  · have := h3 n x0 x1 (by omega)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1
namespace Sol_0
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3464, so 2^3464 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1013 <- 4055443429141441 (prime factor of 2^3464 + 1).
-- Contradiction: 13 ^ 2 divides 1013 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_4055443429141441 : Nat.Prime 4055443429141441 := by
  refine lucas_primality 4055443429141441 (33 : ZMod 4055443429141441) ?_ (fun q hq hd => ?_)
  · rw [show 4055443429141441 - 1 = 4055443429141440 from by norm_num]
    reduce_mod_char
  · have e : 4055443429141441 - 1 = [2 ^ 6, 3 ^ 3, 5 ^ 1, 7 ^ 1, 73 ^ 1, 433 ^ 1, 2121367 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 2 = 2027721714570720 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 2027721714570720 = ((4055443429141440 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 3 = 1351814476380480 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 1351814476380480 = ((3043805035249569 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 5 = 811088685828288 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 811088685828288 = ((1008985297582946 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 7 = 579349061305920 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 579349061305920 = ((3589598177235617 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 73 = 55554019577280 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 55554019577280 = ((3621295159825569 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 433 = 9365920159680 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 9365920159680 = ((2906669478686150 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4055443429141441 - 1) / 2121367 = 1911712320 from by norm_num]
      have h2 : (33 : ZMod 4055443429141441) ^ 1911712320 = ((2414317195369566 : ℕ) : ZMod 4055443429141441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3464` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3464 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3464 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3464 = (2 ^ 200) ^ 17 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4055443429141441 : 4055443429141441 ∈ P :=
    S2 4055443429141441 prime_4055443429141441 (by norm_num) (hnz (by norm_num)) (R 4055443429141441 (by norm_num))
  have g1013 : 1013 ∈ P :=
    S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 4055443429141441 g4055443429141441 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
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
  have hD : n.factorization 2 % (2 * 3464) = 3464 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3464 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3464) hD)
end Sol_0
namespace Sol_1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3688, so 2^3688 + 1 divides 2^a + 1.
-- Forced simple primes of n: 199 <- 397 <- 2047164423306703777 (prime factor of 2^3688 + 1).
-- Contradiction: 5 ^ 2 divides 199 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_15419110202057 : Nat.Prime 15419110202057 := by
  refine lucas_primality 15419110202057 (3 : ZMod 15419110202057) ?_ (fun q hq hd => ?_)
  · rw [show 15419110202057 - 1 = 15419110202056 from by norm_num]
    reduce_mod_char
  · have e : 15419110202057 - 1 = [2 ^ 3, 11 ^ 1, 6733 ^ 1, 26023639 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 2 = 7709555101028 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 7709555101028 = ((15419110202056 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 11 = 1401737291096 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 1401737291096 = ((2429294456856 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 6733 = 2290080232 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 2290080232 = ((12509395064778 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15419110202057 - 1) / 26023639 = 592504 from by norm_num]
      have h2 : (3 : ZMod 15419110202057) ^ 592504 = ((8463033114971 : ℕ) : ZMod 15419110202057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2047164423306703777 : Nat.Prime 2047164423306703777 := by
  refine lucas_primality 2047164423306703777 (5 : ZMod 2047164423306703777) ?_ (fun q hq hd => ?_)
  · rw [show 2047164423306703777 - 1 = 2047164423306703776 from by norm_num]
    reduce_mod_char
  · have e : 2047164423306703777 - 1 = [2 ^ 5, 3 ^ 2, 461 ^ 1, 15419110202057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 2 = 1023582211653351888 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 1023582211653351888 = ((2047164423306703776 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 3 = 682388141102234592 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 682388141102234592 = ((275829078960387496 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 461 = 4440703738192416 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 4440703738192416 = ((1565922388609257336 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_15419110202057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2047164423306703777 - 1) / 15419110202057 = 132768 from by norm_num]
      have h2 : (5 : ZMod 2047164423306703777) ^ 132768 = ((79267636289624824 : ℕ) : ZMod 2047164423306703777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3688` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3688 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3688 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3688 = (2 ^ 200) ^ 18 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2047164423306703777 : 2047164423306703777 ∈ P :=
    S2 2047164423306703777 prime_2047164423306703777 (by norm_num) (hnz (by norm_num)) (R 2047164423306703777 (by norm_num))
  have g397 : 397 ∈ P :=
    S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2047164423306703777 g2047164423306703777 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

end OMA.Helpers

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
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
  have hD : n.factorization 2 % (2 * 3688) = 3688 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3688 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3688) hD)
end Sol_1
namespace Sol_2
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H1.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 5288, so 2^5288 + 1 divides 2^a + 1.
-- Forced simple primes of n: 97 <- 193 <- 1426322779259222165921 (prime factor of 2^5288 + 1).
-- Contradiction: 7 ^ 2 divides 97 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.HelpersH3k661

theorem prime_666192972989 : Nat.Prime 666192972989 := by
  refine lucas_primality 666192972989 (2 : ZMod 666192972989) ?_ (fun q hq hd => ?_)
  · rw [show 666192972989 - 1 = 666192972988 from by norm_num]
    reduce_mod_char
  · have e : 666192972989 - 1 = [2 ^ 2, 19 ^ 1, 307 ^ 1, 1039 ^ 1, 27481 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (666192972989 - 1) / 2 = 333096486494 from by norm_num]
      have h2 : (2 : ZMod 666192972989) ^ 333096486494 = ((666192972988 : ℕ) : ZMod 666192972989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (666192972989 - 1) / 19 = 35062788052 from by norm_num]
      have h2 : (2 : ZMod 666192972989) ^ 35062788052 = ((426668609429 : ℕ) : ZMod 666192972989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (666192972989 - 1) / 307 = 2170009684 from by norm_num]
      have h2 : (2 : ZMod 666192972989) ^ 2170009684 = ((185125656262 : ℕ) : ZMod 666192972989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (666192972989 - 1) / 1039 = 641186692 from by norm_num]
      have h2 : (2 : ZMod 666192972989) ^ 641186692 = ((410540724467 : ℕ) : ZMod 666192972989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (666192972989 - 1) / 27481 = 24241948 from by norm_num]
      have h2 : (2 : ZMod 666192972989) ^ 24241948 = ((438081360725 : ℕ) : ZMod 666192972989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_13486410545189317 : Nat.Prime 13486410545189317 := by
  refine lucas_primality 13486410545189317 (6 : ZMod 13486410545189317) ?_ (fun q hq hd => ?_)
  · rw [show 13486410545189317 - 1 = 13486410545189316 from by norm_num]
    reduce_mod_char
  · have e : 13486410545189317 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 241 ^ 1, 666192972989 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13486410545189317 - 1) / 2 = 6743205272594658 from by norm_num]
      have h2 : (6 : ZMod 13486410545189317) ^ 6743205272594658 = ((13486410545189316 : ℕ) : ZMod 13486410545189317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13486410545189317 - 1) / 3 = 4495470181729772 from by norm_num]
      have h2 : (6 : ZMod 13486410545189317) ^ 4495470181729772 = ((6189362580386294 : ℕ) : ZMod 13486410545189317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13486410545189317 - 1) / 7 = 1926630077884188 from by norm_num]
      have h2 : (6 : ZMod 13486410545189317) ^ 1926630077884188 = ((12778491695141595 : ℕ) : ZMod 13486410545189317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13486410545189317 - 1) / 241 = 55960209731076 from by norm_num]
      have h2 : (6 : ZMod 13486410545189317) ^ 55960209731076 = ((6261564817138334 : ℕ) : ZMod 13486410545189317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_666192972989).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13486410545189317 - 1) / 666192972989 = 20244 from by norm_num]
      have h2 : (6 : ZMod 13486410545189317) ^ 20244 = ((7272896449478026 : ℕ) : ZMod 13486410545189317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1426322779259222165921 : Nat.Prime 1426322779259222165921 := by
  refine lucas_primality 1426322779259222165921 (3 : ZMod 1426322779259222165921) ?_ (fun q hq hd => ?_)
  · rw [show 1426322779259222165921 - 1 = 1426322779259222165920 from by norm_num]
    reduce_mod_char
  · have e : 1426322779259222165921 - 1 = [2 ^ 5, 5 ^ 1, 661 ^ 1, 13486410545189317 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1426322779259222165921 - 1) / 2 = 713161389629611082960 from by norm_num]
      have h2 : (3 : ZMod 1426322779259222165921) ^ 713161389629611082960 = ((1426322779259222165920 : ℕ) : ZMod 1426322779259222165921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1426322779259222165921 - 1) / 5 = 285264555851844433184 from by norm_num]
      have h2 : (3 : ZMod 1426322779259222165921) ^ 285264555851844433184 = ((291130974014259517303 : ℕ) : ZMod 1426322779259222165921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1426322779259222165921 - 1) / 661 = 2157825687230290720 from by norm_num]
      have h2 : (3 : ZMod 1426322779259222165921) ^ 2157825687230290720 = ((1122788299225241155676 : ℕ) : ZMod 1426322779259222165921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_13486410545189317).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1426322779259222165921 - 1) / 13486410545189317 = 105760 from by norm_num]
      have h2 : (3 : ZMod 1426322779259222165921) ^ 105760 = ((568430665010992869820 : ℕ) : ZMod 1426322779259222165921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `5288` when a power of `3` is the only repeated odd prime power. -/
theorem no_class_5288 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 5288 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 5288 = (2 ^ 200) ^ 26 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have gq : 1426322779259222165921 ∈ P :=
    S2 1426322779259222165921 prime_1426322779259222165921 (by norm_num) (hnz (by norm_num))
      (R 1426322779259222165921 (by norm_num))
  have g193 : 193 ∈ P :=
    S1 193 (by norm_num) (by norm_num) (hnz (by norm_num)) 1426322779259222165921 gq (by norm_num)
  have g97 : 97 ∈ P :=
    S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 193 g193 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

end OMA.HelpersH3k661

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.H3 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 5288) = 5288 := by
    rw [ha]
    exact hcls
  exact OMA.HelpersH3k661.no_class_5288 hP E (two_pow_add_one_dvd_of_odd_mul (d := 5288) hD)
end Sol_2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H1_R1.main Sol_0.solution Sol_1.solution Sol_2.solution
