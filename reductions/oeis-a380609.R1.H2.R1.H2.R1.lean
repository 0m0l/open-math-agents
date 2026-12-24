import OMAReductions.R_oeis_a380609_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a380609.R1.H2.R1 at p = 900 (cases in [601, 900]). -/

namespace OMA.R_oeis_a380609_R1_H2_R1_H2_R1

open OMA.S_oeis_a380609

private lemma not_prime_of_fac {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma gpf_mul_le {a b q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a.primeFactors.sup id ≤ q) (h2 : b.primeFactors.sup id ≤ q) :
    (a * b).primeFactors.sup id ≤ q := by
  rw [Nat.primeFactors_mul ha hb, Finset.sup_union]
  exact sup_le h1 h2

private lemma gpf_prime_le {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) :
    p.primeFactors.sup id ≤ q := by
  rw [hp.primeFactors, Finset.sup_singleton]
  exact hpq

private lemma gpf_prime_pow_le {n p k q : ℕ} (hn : n = p ^ k) (hp : p.Prime) (hpq : p ≤ q) :
    n.primeFactors.sup id ≤ q := by
  subst hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.primeFactors_pow p hk.ne']; exact gpf_prime_le hp hpq

private lemma f_eq_of_mul {p m q : ℕ} (hnm : 2 * p + 1 = m * q) (hm : m ≠ 0) (hq : q.Prime)
    (hle : m.primeFactors.sup id ≤ q) : f p = q := by
  unfold f gpf
  rw [hnm]
  apply le_antisymm
  · exact gpf_mul_le hm hq.ne_zero hle (gpf_prime_le hq le_rfl)
  · exact Finset.le_sup (f := id)
      (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q m, mul_ne_zero hm hq.ne_zero⟩)

private lemma reach_step {a b : ℕ} (h1 : f a = b) (h2 : ∃ k : ℕ, f^[k] b = 3) : ∃ k : ℕ, f^[k] a = 3 := by
  rcases h2 with ⟨k, hk⟩
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, h1]; exact hk⟩

private theorem reach_3 : ∃ k : ℕ, f^[k] 3 = 3 := ⟨0, rfl⟩
private theorem reach_13 : ∃ k : ℕ, f^[k] 13 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 3))) reach_3
private theorem reach_19 : ∃ k : ℕ, f^[k] 19 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13))) reach_13
private theorem reach_47 : ∃ k : ℕ, f^[k] 47 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 19))) reach_19
private theorem reach_23 : ∃ k : ℕ, f^[k] 23 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_47
private theorem reach_11 : ∃ k : ℕ, f^[k] 11 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_23
private theorem reach_5 : ∃ k : ℕ, f^[k] 5 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_11
private theorem reach_7 : ∃ k : ℕ, f^[k] 7 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))) reach_5
private theorem reach_17 : ∃ k : ℕ, f^[k] 17 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7))) reach_7
private theorem reach_59 : ∃ k : ℕ, f^[k] 59 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 17))) reach_17
private theorem reach_29 : ∃ k : ℕ, f^[k] 29 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_59
private theorem reach_31 : ∃ k : ℕ, f^[k] 31 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 7))) reach_7
private theorem reach_37 : ∃ k : ℕ, f^[k] 37 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))) reach_5
private theorem reach_67 : ∃ k : ℕ, f^[k] 67 = 3 := reach_step (f_eq_of_mul (m := 27) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 27) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 5))) reach_5
private theorem reach_167 : ∃ k : ℕ, f^[k] 167 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 67))) reach_67
private theorem reach_83 : ∃ k : ℕ, f^[k] 83 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 167) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_167
private theorem reach_41 : ∃ k : ℕ, f^[k] 41 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 83) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_83
private theorem reach_43 : ∃ k : ℕ, f^[k] 43 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 29))) reach_29
private theorem reach_107 : ∃ k : ℕ, f^[k] 107 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 43))) reach_43
private theorem reach_53 : ∃ k : ℕ, f^[k] 53 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 107) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_107
private theorem reach_61 : ∃ k : ℕ, f^[k] 61 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 41))) reach_41
private theorem reach_71 : ∃ k : ℕ, f^[k] 71 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 13))) reach_13
private theorem reach_73 : ∃ k : ℕ, f^[k] 73 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)))) reach_7
private theorem reach_79 : ∃ k : ℕ, f^[k] 79 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 53))) reach_53
private theorem reach_97 : ∃ k : ℕ, f^[k] 97 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)))) reach_13
private theorem reach_101 : ∃ k : ℕ, f^[k] 101 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 29))) reach_29
private theorem reach_109 : ∃ k : ℕ, f^[k] 109 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 73))) reach_73
private theorem reach_157 : ∃ k : ℕ, f^[k] 157 = 3 := reach_step (f_eq_of_mul (m := 45) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 9 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7)))) reach_7
private theorem reach_163 : ∃ k : ℕ, f^[k] 163 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 109) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 109))) reach_109
private theorem reach_181 : ∃ k : ℕ, f^[k] 181 = 3 := reach_step (f_eq_of_mul (m := 33) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 11)))) reach_11
private theorem reach_383 : ∃ k : ℕ, f^[k] 383 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 59))) reach_59
private theorem reach_191 : ∃ k : ℕ, f^[k] 191 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 383) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_383
private theorem reach_271 : ∃ k : ℕ, f^[k] 271 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 181) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 181))) reach_181
private theorem reach_563 : ∃ k : ℕ, f^[k] 563 = 3 := reach_step (f_eq_of_mul (m := 49) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 49) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num : 7 ≤ 23))) reach_23
private theorem reach_281 : ∃ k : ℕ, f^[k] 281 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 563) (by norm_num) (by norm_num) (by norm_num) (by simp)) reach_563
private theorem reach_331 : ∃ k : ℕ, f^[k] 331 = 3 := reach_step (f_eq_of_mul (m := 39) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 13 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 17)))) reach_17
private theorem reach_401 : ∃ k : ℕ, f^[k] 401 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 73))) reach_73
private theorem reach_409 : ∃ k : ℕ, f^[k] 409 = 3 := reach_step (f_eq_of_mul (m := 63) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 9 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13)))) reach_13
private theorem reach_421 : ∃ k : ℕ, f^[k] 421 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 281) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 281))) reach_281
private theorem reach_449 : ∃ k : ℕ, f^[k] 449 = 3 := reach_step (f_eq_of_mul (m := 29) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 29) (by norm_num : 29 ≤ 31))) reach_31
private theorem reach_461 : ∃ k : ℕ, f^[k] 461 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 71))) reach_71
private theorem reach_541 : ∃ k : ℕ, f^[k] 541 = 3 := reach_step (f_eq_of_mul (m := 57) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 19 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 19)))) reach_19
private theorem reach_569 : ∃ k : ℕ, f^[k] 569 = 3 := reach_step (f_eq_of_mul (m := 17) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 17) (by norm_num : 17 ≤ 67))) reach_67
private theorem reach_601 : ∃ k : ℕ, f^[k] 601 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 401) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 401))) reach_401
private theorem reach_607 : ∃ k : ℕ, f^[k] 607 = 3 := reach_step (f_eq_of_mul (m := 243) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 243) (p := 3) (k := 5) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 5))) reach_5
private theorem reach_613 : ∃ k : ℕ, f^[k] 613 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 409) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 409))) reach_409
private theorem reach_617 : ∃ k : ℕ, f^[k] 617 = 3 := reach_step (f_eq_of_mul (m := 65) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 13 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 19)))) reach_19
private theorem reach_619 : ∃ k : ℕ, f^[k] 619 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 59)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 59)))) reach_59
private theorem reach_631 : ∃ k : ℕ, f^[k] 631 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 421) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 421))) reach_421
private theorem reach_643 : ∃ k : ℕ, f^[k] 643 = 3 := reach_step (f_eq_of_mul (m := 99) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 9 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 13)))) reach_13
private theorem reach_647 : ∃ k : ℕ, f^[k] 647 = 3 := reach_step (f_eq_of_mul (m := 35) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 37)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 37)))) reach_37
private theorem reach_661 : ∃ k : ℕ, f^[k] 661 = 3 := reach_step (f_eq_of_mul (m := 189) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 27 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_pow_le (n := 27) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)))) reach_7
private theorem reach_673 : ∃ k : ℕ, f^[k] 673 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 449) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 449))) reach_449
private theorem reach_677 : ∃ k : ℕ, f^[k] 677 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 271) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 271))) reach_271
private theorem reach_691 : ∃ k : ℕ, f^[k] 691 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 461) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 461))) reach_461
private theorem reach_701 : ∃ k : ℕ, f^[k] 701 = 3 := reach_step (f_eq_of_mul (m := 23) (q := 61) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 23) (by norm_num : 23 ≤ 61))) reach_61
private theorem reach_709 : ∃ k : ℕ, f^[k] 709 = 3 := reach_step (f_eq_of_mul (m := 33) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 43)))) reach_43
private theorem reach_727 : ∃ k : ℕ, f^[k] 727 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 97) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 97)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 97)))) reach_97
private theorem reach_733 : ∃ k : ℕ, f^[k] 733 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 163) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 163))) reach_163
private theorem reach_739 : ∃ k : ℕ, f^[k] 739 = 3 := reach_step (f_eq_of_mul (m := 51) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 17 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 29)) (gpf_prime_le (by norm_num : Nat.Prime 17) (by norm_num : 17 ≤ 29)))) reach_29
private theorem reach_751 : ∃ k : ℕ, f^[k] 751 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 167) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 167))) reach_167
private theorem reach_757 : ∃ k : ℕ, f^[k] 757 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 101) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 101)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 101)))) reach_101
private theorem reach_769 : ∃ k : ℕ, f^[k] 769 = 3 := reach_step (f_eq_of_mul (m := 81) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 81) (p := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 19))) reach_19
private theorem reach_773 : ∃ k : ℕ, f^[k] 773 = 3 := reach_step (f_eq_of_mul (m := 91) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 7 ≠ 0) (by norm_num : 13 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 17)))) reach_17
private theorem reach_787 : ∃ k : ℕ, f^[k] 787 = 3 := reach_step (f_eq_of_mul (m := 225) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 9 ≠ 0) (by norm_num : 25 ≠ 0) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 7)) (gpf_prime_pow_le (n := 25) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num : 5 ≤ 7)))) reach_7
private theorem reach_797 : ∃ k : ℕ, f^[k] 797 = 3 := reach_step (f_eq_of_mul (m := 55) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 29)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 29)))) reach_29
private theorem reach_811 : ∃ k : ℕ, f^[k] 811 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 541) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 541))) reach_541
private theorem reach_821 : ∃ k : ℕ, f^[k] 821 = 3 := reach_step (f_eq_of_mul (m := 31) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 31) (by norm_num : 31 ≤ 53))) reach_53
private theorem reach_823 : ∃ k : ℕ, f^[k] 823 = 3 := reach_step (f_eq_of_mul (m := 27) (q := 61) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 27) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 61))) reach_61
private theorem reach_827 : ∃ k : ℕ, f^[k] 827 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 331) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 331))) reach_331
private theorem reach_829 : ∃ k : ℕ, f^[k] 829 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 79) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 79)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 79)))) reach_79
private theorem reach_839 : ∃ k : ℕ, f^[k] 839 = 3 := reach_step (f_eq_of_mul (m := 23) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 23) (by norm_num : 23 ≤ 73))) reach_73
private theorem reach_853 : ∃ k : ℕ, f^[k] 853 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 569) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 569))) reach_569
private theorem reach_857 : ∃ k : ℕ, f^[k] 857 = 3 := reach_step (f_eq_of_mul (m := 245) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 49 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7)) (gpf_prime_pow_le (n := 49) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num : 7 ≤ 7)))) reach_7
private theorem reach_859 : ∃ k : ℕ, f^[k] 859 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 191) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 9) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 191))) reach_191
private theorem reach_863 : ∃ k : ℕ, f^[k] 863 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 157) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 157))) reach_157
private theorem reach_877 : ∃ k : ℕ, f^[k] 877 = 3 := reach_step (f_eq_of_mul (m := 135) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 27 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_pow_le (n := 27) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)))) reach_13
private theorem reach_881 : ∃ k : ℕ, f^[k] 881 = 3 := reach_step (f_eq_of_mul (m := 41) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 41) (by norm_num : 41 ≤ 43))) reach_43
private theorem reach_883 : ∃ k : ℕ, f^[k] 883 = 3 := reach_step (f_eq_of_mul (m := 57) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 19 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 31)) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 31)))) reach_31
private theorem reach_887 : ∃ k : ℕ, f^[k] 887 = 3 := reach_step (f_eq_of_mul (m := 25) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_pow_le (n := 25) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num : 5 ≤ 71))) reach_71

private theorem case_601 : ∃ k : ℕ, f^[k] 601 = 3 := reach_601
private theorem case_607 : ∃ k : ℕ, f^[k] 607 = 3 := reach_607
private theorem case_613 : ∃ k : ℕ, f^[k] 613 = 3 := reach_613
private theorem case_617 : ∃ k : ℕ, f^[k] 617 = 3 := reach_617
private theorem case_619 : ∃ k : ℕ, f^[k] 619 = 3 := reach_619
private theorem case_631 : ∃ k : ℕ, f^[k] 631 = 3 := reach_631
private theorem case_643 : ∃ k : ℕ, f^[k] 643 = 3 := reach_643
private theorem case_647 : ∃ k : ℕ, f^[k] 647 = 3 := reach_647
private theorem case_661 : ∃ k : ℕ, f^[k] 661 = 3 := reach_661
private theorem case_673 : ∃ k : ℕ, f^[k] 673 = 3 := reach_673
private theorem case_677 : ∃ k : ℕ, f^[k] 677 = 3 := reach_677
private theorem case_691 : ∃ k : ℕ, f^[k] 691 = 3 := reach_691
private theorem case_701 : ∃ k : ℕ, f^[k] 701 = 3 := reach_701
private theorem case_709 : ∃ k : ℕ, f^[k] 709 = 3 := reach_709
private theorem case_727 : ∃ k : ℕ, f^[k] 727 = 3 := reach_727
private theorem case_733 : ∃ k : ℕ, f^[k] 733 = 3 := reach_733
private theorem case_739 : ∃ k : ℕ, f^[k] 739 = 3 := reach_739
private theorem case_751 : ∃ k : ℕ, f^[k] 751 = 3 := reach_751
private theorem case_757 : ∃ k : ℕ, f^[k] 757 = 3 := reach_757
private theorem case_769 : ∃ k : ℕ, f^[k] 769 = 3 := reach_769
private theorem case_773 : ∃ k : ℕ, f^[k] 773 = 3 := reach_773
private theorem case_787 : ∃ k : ℕ, f^[k] 787 = 3 := reach_787
private theorem case_797 : ∃ k : ℕ, f^[k] 797 = 3 := reach_797
private theorem case_811 : ∃ k : ℕ, f^[k] 811 = 3 := reach_811
private theorem case_821 : ∃ k : ℕ, f^[k] 821 = 3 := reach_821
private theorem case_823 : ∃ k : ℕ, f^[k] 823 = 3 := reach_823
private theorem case_827 : ∃ k : ℕ, f^[k] 827 = 3 := reach_827
private theorem case_829 : ∃ k : ℕ, f^[k] 829 = 3 := reach_829
private theorem case_839 : ∃ k : ℕ, f^[k] 839 = 3 := reach_839
private theorem case_853 : ∃ k : ℕ, f^[k] 853 = 3 := reach_853
private theorem case_857 : ∃ k : ℕ, f^[k] 857 = 3 := reach_857
private theorem case_859 : ∃ k : ℕ, f^[k] 859 = 3 := reach_859
private theorem case_863 : ∃ k : ℕ, f^[k] 863 = 3 := reach_863
private theorem case_877 : ∃ k : ℕ, f^[k] 877 = 3 := reach_877
private theorem case_881 : ∃ k : ℕ, f^[k] 881 = 3 := reach_881
private theorem case_883 : ∃ k : ℕ, f^[k] 883 = 3 := reach_883
private theorem case_887 : ∃ k : ℕ, f^[k] 887 = 3 := reach_887

private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact case_601
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_607
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_613
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_617
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_619
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_631
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_643
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_647
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_661
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_673
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_677
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_691
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact case_701
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_709
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_727
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_733
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_739
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact case_751
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_757
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_769
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_773
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_787
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_797
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem block_801_825 (p : ℕ) (hlo : 801 ≤ p) (hhi : p ≤ 825) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd (by norm_num) hc
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_811
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_821
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_823
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
private theorem block_826_850 (p : ℕ) (hlo : 826 ≤ p) (hhi : p ≤ 850) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_827
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_829
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_839
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem block_851_875 (p : ℕ) (hlo : 851 ≤ p) (hhi : p ≤ 875) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_853
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_857
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_859
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_863
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
private theorem block_876_900 (p : ℕ) (hlo : 876 ≤ p) (hhi : p ≤ 900) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_877
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_881
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_883
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact case_887
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exfalso; exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))

def H1 : Prop := ∀ p : ℕ, 600 < p → p ≤ 900 → p.Prime → ¬ (2 * p + 1).Prime → ∃ k : ℕ, f^[k] p = 3

def H2 : Prop := ∀ p : ℕ, 900 < p → p.Prime → ¬ (2 * p + 1).Prime → ∃ k : ℕ, f^[k] p = 3

theorem H1_holds : H1 := by
  intro p hlo hhi hp hc
  have h1 : 601 ≤ p := by omega
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p h1 (Nat.lt_succ_iff.mp h626) hp hc
  rcases Nat.lt_or_ge p 651 with h651 | h651
  · exact block_626_650 p h626 (Nat.lt_succ_iff.mp h651) hp hc
  rcases Nat.lt_or_ge p 676 with h676 | h676
  · exact block_651_675 p h651 (Nat.lt_succ_iff.mp h676) hp hc
  rcases Nat.lt_or_ge p 701 with h701 | h701
  · exact block_676_700 p h676 (Nat.lt_succ_iff.mp h701) hp hc
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p h701 (Nat.lt_succ_iff.mp h726) hp hc
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) hp hc
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) hp hc
  rcases Nat.lt_or_ge p 801 with h801 | h801
  · exact block_776_800 p h776 (Nat.lt_succ_iff.mp h801) hp hc
  rcases Nat.lt_or_ge p 826 with h826 | h826
  · exact block_801_825 p h801 (Nat.lt_succ_iff.mp h826) hp hc
  rcases Nat.lt_or_ge p 851 with h851 | h851
  · exact block_826_850 p h826 (Nat.lt_succ_iff.mp h851) hp hc
  rcases Nat.lt_or_ge p 876 with h876 | h876
  · exact block_851_875 p h851 (Nat.lt_succ_iff.mp h876) hp hc
  exact block_876_900 p h876 hhi hp hc

theorem main : H1 → H2 → OMA.R_oeis_a380609_R1_H2_R1.H2 := by
  intro h1 h2 p hlo hp hc
  by_cases hle : p ≤ 900
  · exact h1 p hlo hle hp hc
  · exact h2 p (by omega) hp hc

end OMA.R_oeis_a380609_R1_H2_R1_H2_R1
