import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 1336, so 2^1336 + 1 divides 2^a + 1.
-- Forced simple primes of n: 109857033950628973150800380121227622775122904993 (prime factor of 2^1336 + 1).
-- Contradiction: 7 ^ 2 divides 109857033950628973150800380121227622775122904993 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_67878331813 : Nat.Prime 67878331813 :=
  lcert 5 [2, 2, 3, 3, 137, 13762841] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_1849934249 : Nat.Prime 1849934249 :=
  lcert 3 [2, 2, 2, 199, 397, 2927] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_981444652784527 : Nat.Prime 981444652784527 :=
  lcert 5 [2, 3, 7, 937, 48989, 509071] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 :=
  lcert 3 [2, 3, 3, 5, 5, 157, 1849934249, 981444652784527] (by norm_num) (by reduce_mod_char) (by simp [prime_1849934249, prime_981444652784527] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 :=
  lcert 5 [2, 2, 2, 2, 2, 3, 167, 787, 67878331813, 128272710617725286334033004951] (by norm_num) (by reduce_mod_char) (by simp [prime_67878331813, prime_128272710617725286334033004951] <;> norm_num) (by simp; reduce_mod_char; decide)

/-- `a` is not an odd multiple of `1336` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1336 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1336 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1336 = (2 ^ 200) ^ 6 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109857033950628973150800380121227622775122904993 : 109857033950628973150800380121227622775122904993 ∈ P :=
    S2 109857033950628973150800380121227622775122904993 prime_109857033950628973150800380121227622775122904993 (by norm_num) (hnz (by norm_num)) (R 109857033950628973150800380121227622775122904993 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109857033950628973150800380121227622775122904993 g109857033950628973150800380121227622775122904993 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1336) = 1336 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1336 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1336) hD)
