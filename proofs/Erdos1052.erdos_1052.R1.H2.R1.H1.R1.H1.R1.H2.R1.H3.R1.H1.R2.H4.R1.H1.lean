import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H4.R1.H1
-- a = 401 mod 802. Two prime factors of 2^401+1 force two distinct sources of 5, contradicting S3.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem prime_33756563 : Nat.Prime 33756563 :=
  lcert 2 [2, 7, 311, 7753] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_1080210017 : Nat.Prime 1080210017 :=
  lcert 3 [2, 2, 2, 2, 2, 33756563] (by norm_num) (by reduce_mod_char) (by simp [prime_33756563] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_47529240749 : Nat.Prime 47529240749 :=
  lcert 2 [2, 2, 11, 1080210017] (by norm_num) (by reduce_mod_char) (by simp [prime_1080210017] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_3178641606717935496778334833 : Nat.Prime 3178641606717935496778334833 :=
  lcert 11 [2, 2, 2, 2, 3, 31, 59, 401, 6451, 294479, 47529240749] (by norm_num) (by reduce_mod_char) (by simp [prime_47529240749] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_18885983617 : Nat.Prime 18885983617 :=
  lcert 15 [2, 2, 2, 2, 2, 2, 2, 3, 3, 401, 40883] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_304612639 : Nat.Prime 304612639 :=
  lcert 7 [2, 3, 11, 37, 124739] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

private theorem k_step {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, _, _⟩ := facts hP hK E
  have hdiv1 : 3178641606717935496778334833 ∣ 2 ^ 401 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have hdiv2 : 18885983617 ∣ 2 ^ 401 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have gp1 : 3178641606717935496778334833 ∈ P :=
    S2 3178641606717935496778334833 prime_3178641606717935496778334833 (by norm_num) (hnz (by norm_num)) (hdiv1.trans hd)
  have g619 : 619 ∈ P :=
    S1 619 (by norm_num) (by norm_num) (hnz (by norm_num)) 3178641606717935496778334833 gp1 (by norm_num)
  have gp2 : 18885983617 ∈ P :=
    S2 18885983617 prime_18885983617 (by norm_num) (hnz (by norm_num)) (hdiv2.trans hd)
  have gq2 : 304612639 ∈ P :=
    S1 304612639 prime_304612639 (by norm_num) (hnz (by norm_num)) 18885983617 gp2 (by norm_num)
  have heq := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 619 g619 304612639 gq2 (by norm_num) (by norm_num)
  norm_num at heq

private theorem absurd_step {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 802 = 401) : False := by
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
  have hD : n.factorization 2 % (2 * 401) = 401 := by
    rw [ha]
    exact hcls
  exact k_step hP E (two_pow_add_one_dvd_of_odd_mul (d := 401) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H4_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_step h hiff hcls).elim
