import OMAReductions.R_oeis_a380609_R1
import Mathlib

/-! Threshold split for H2 of oeis-a380609.R1 at p = 600. Proves all 82 primes p ≤ 600 with 2p+1 composite. -/

namespace OMA.R_oeis_a380609_R1_H2_R1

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
private theorem reach_13 : ∃ k : ℕ, f^[k] 13 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))) reach_3
private theorem reach_19 : ∃ k : ℕ, f^[k] 19 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13))) reach_13
private theorem reach_47 : ∃ k : ℕ, f^[k] 47 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 19))) reach_19
private theorem reach_23 : ∃ k : ℕ, f^[k] 23 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 47)) reach_47
private theorem reach_11 : ∃ k : ℕ, f^[k] 11 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 23)) reach_23
private theorem reach_5 : ∃ k : ℕ, f^[k] 5 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 11)) reach_11
private theorem reach_7 : ∃ k : ℕ, f^[k] 7 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))) reach_5
private theorem reach_17 : ∃ k : ℕ, f^[k] 17 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7))) reach_7
private theorem reach_31 : ∃ k : ℕ, f^[k] 31 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)))) reach_7
private theorem reach_37 : ∃ k : ℕ, f^[k] 37 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))) reach_5
private theorem reach_59 : ∃ k : ℕ, f^[k] 59 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 17))) reach_17
private theorem reach_29 : ∃ k : ℕ, f^[k] 29 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 59)) reach_59
private theorem reach_43 : ∃ k : ℕ, f^[k] 43 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 29))) reach_29
private theorem reach_67 : ∃ k : ℕ, f^[k] 67 = 3 := reach_step (f_eq_of_mul (m := 27) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))))) reach_5
private theorem reach_167 : ∃ k : ℕ, f^[k] 167 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 67))) reach_67
private theorem reach_83 : ∃ k : ℕ, f^[k] 83 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 167) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 167)) reach_167
private theorem reach_41 : ∃ k : ℕ, f^[k] 41 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 83) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 83)) reach_83
private theorem reach_61 : ∃ k : ℕ, f^[k] 61 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 41))) reach_41
private theorem reach_71 : ∃ k : ℕ, f^[k] 71 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 13))) reach_13
private theorem reach_73 : ∃ k : ℕ, f^[k] 73 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)))) reach_7
private theorem reach_107 : ∃ k : ℕ, f^[k] 107 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 43))) reach_43
private theorem reach_53 : ∃ k : ℕ, f^[k] 53 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 107) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 107)) reach_107
private theorem reach_79 : ∃ k : ℕ, f^[k] 79 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 53))) reach_53
private theorem reach_97 : ∃ k : ℕ, f^[k] 97 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)))) reach_13
private theorem reach_101 : ∃ k : ℕ, f^[k] 101 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 29))) reach_29
private theorem reach_103 : ∃ k : ℕ, f^[k] 103 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 23)))) reach_23
private theorem reach_109 : ∃ k : ℕ, f^[k] 109 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 73))) reach_73
private theorem reach_127 : ∃ k : ℕ, f^[k] 127 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17)))) reach_17
private theorem reach_137 : ∃ k : ℕ, f^[k] 137 = 3 := reach_step (f_eq_of_mul (m := 25) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11)))) reach_11
private theorem reach_139 : ∃ k : ℕ, f^[k] 139 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 31)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 31)))) reach_31
private theorem reach_149 : ∃ k : ℕ, f^[k] 149 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 23))) reach_23
private theorem reach_151 : ∃ k : ℕ, f^[k] 151 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 101) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 101))) reach_101
private theorem reach_157 : ∃ k : ℕ, f^[k] 157 = 3 := reach_step (f_eq_of_mul (m := 45) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 15 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7))))) reach_7
private theorem reach_163 : ∃ k : ℕ, f^[k] 163 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 109) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 109))) reach_109
private theorem reach_181 : ∃ k : ℕ, f^[k] 181 = 3 := reach_step (f_eq_of_mul (m := 33) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 11)))) reach_11
private theorem reach_193 : ∃ k : ℕ, f^[k] 193 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)))) reach_43
private theorem reach_197 : ∃ k : ℕ, f^[k] 197 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 79) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 79))) reach_79
private theorem reach_199 : ∃ k : ℕ, f^[k] 199 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 19)))) reach_19
private theorem reach_211 : ∃ k : ℕ, f^[k] 211 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 47) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 47)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 47)))) reach_47
private theorem reach_223 : ∃ k : ℕ, f^[k] 223 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 149) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 149))) reach_149
private theorem reach_227 : ∃ k : ℕ, f^[k] 227 = 3 := reach_step (f_eq_of_mul (m := 35) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13)))) reach_13
private theorem reach_229 : ∃ k : ℕ, f^[k] 229 = 3 := reach_step (f_eq_of_mul (m := 27) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17))))) reach_17
private theorem reach_241 : ∃ k : ℕ, f^[k] 241 = 3 := reach_step (f_eq_of_mul (m := 21) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)))) reach_23
private theorem reach_257 : ∃ k : ℕ, f^[k] 257 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 103) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 103))) reach_103
private theorem reach_263 : ∃ k : ℕ, f^[k] 263 = 3 := reach_step (f_eq_of_mul (m := 17) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 17) (by norm_num : 17 ≤ 31))) reach_31
private theorem reach_269 : ∃ k : ℕ, f^[k] 269 = 3 := reach_step (f_eq_of_mul (m := 49) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 7 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 11)))) reach_11
private theorem reach_271 : ∃ k : ℕ, f^[k] 271 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 181) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 181))) reach_181
private theorem reach_277 : ∃ k : ℕ, f^[k] 277 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 37)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 37)))) reach_37
private theorem reach_283 : ∃ k : ℕ, f^[k] 283 = 3 := reach_step (f_eq_of_mul (m := 81) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 27 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)))))) reach_7
private theorem reach_307 : ∃ k : ℕ, f^[k] 307 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 41)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 41)))) reach_41
private theorem reach_887 : ∃ k : ℕ, f^[k] 887 = 3 := reach_step (f_eq_of_mul (m := 25) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 71)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 71)))) reach_71
private theorem reach_443 : ∃ k : ℕ, f^[k] 443 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 887) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 887)) reach_887
private theorem reach_2879 : ∃ k : ℕ, f^[k] 2879 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 443) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 443))) reach_443
private theorem reach_1439 : ∃ k : ℕ, f^[k] 1439 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 2879) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 2879)) reach_2879
private theorem reach_719 : ∃ k : ℕ, f^[k] 719 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 1439) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 1439)) reach_1439
private theorem reach_359 : ∃ k : ℕ, f^[k] 359 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 719) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 719)) reach_719
private theorem reach_179 : ∃ k : ℕ, f^[k] 179 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 359) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 359)) reach_359
private theorem reach_89 : ∃ k : ℕ, f^[k] 89 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 179) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 179)) reach_179
private theorem reach_311 : ∃ k : ℕ, f^[k] 311 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 89) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 89))) reach_89
private theorem reach_313 : ∃ k : ℕ, f^[k] 313 = 3 := reach_step (f_eq_of_mul (m := 33) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 19)))) reach_19
private theorem reach_317 : ∃ k : ℕ, f^[k] 317 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 127) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 127))) reach_127
private theorem reach_331 : ∃ k : ℕ, f^[k] 331 = 3 := reach_step (f_eq_of_mul (m := 39) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 13 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 17)))) reach_17
private theorem reach_337 : ∃ k : ℕ, f^[k] 337 = 3 := reach_step (f_eq_of_mul (m := 135) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 45 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 15 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))))) reach_5
private theorem reach_347 : ∃ k : ℕ, f^[k] 347 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 139) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 139))) reach_139
private theorem reach_467 : ∃ k : ℕ, f^[k] 467 = 3 := reach_step (f_eq_of_mul (m := 55) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 17)))) reach_17
private theorem reach_233 : ∃ k : ℕ, f^[k] 233 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 467) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 467)) reach_467
private theorem reach_349 : ∃ k : ℕ, f^[k] 349 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 233) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 233))) reach_233
private theorem reach_353 : ∃ k : ℕ, f^[k] 353 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 101) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 101))) reach_101
private theorem reach_367 : ∃ k : ℕ, f^[k] 367 = 3 := reach_step (f_eq_of_mul (m := 105) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 35 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7))))) reach_7
private theorem reach_373 : ∃ k : ℕ, f^[k] 373 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 83) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 83)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 83)))) reach_83
private theorem reach_379 : ∃ k : ℕ, f^[k] 379 = 3 := reach_step (f_eq_of_mul (m := 33) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 11 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 23)))) reach_23
private theorem reach_383 : ∃ k : ℕ, f^[k] 383 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 59))) reach_59
private theorem reach_389 : ∃ k : ℕ, f^[k] 389 = 3 := reach_step (f_eq_of_mul (m := 19) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 41))) reach_41
private theorem reach_397 : ∃ k : ℕ, f^[k] 397 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 53)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 53)))) reach_53
private theorem reach_401 : ∃ k : ℕ, f^[k] 401 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 73))) reach_73
private theorem reach_409 : ∃ k : ℕ, f^[k] 409 = 3 := reach_step (f_eq_of_mul (m := 63) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 21 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13))))) reach_13
private theorem reach_563 : ∃ k : ℕ, f^[k] 563 = 3 := reach_step (f_eq_of_mul (m := 49) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 7 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)))) reach_23
private theorem reach_281 : ∃ k : ℕ, f^[k] 281 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 563) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 563)) reach_563
private theorem reach_421 : ∃ k : ℕ, f^[k] 421 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 281) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 281))) reach_281
private theorem reach_433 : ∃ k : ℕ, f^[k] 433 = 3 := reach_step (f_eq_of_mul (m := 51) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 17 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 17) (by norm_num : 17 ≤ 17)))) reach_17
private theorem reach_587 : ∃ k : ℕ, f^[k] 587 = 3 := reach_step (f_eq_of_mul (m := 25) (q := 47) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 47)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 47)))) reach_47
private theorem reach_293 : ∃ k : ℕ, f^[k] 293 = 3 := reach_step (f_eq_of_mul (m := 1) (q := 587) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 587)) reach_587
private theorem reach_439 : ∃ k : ℕ, f^[k] 439 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 293) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 293))) reach_293
private theorem reach_449 : ∃ k : ℕ, f^[k] 449 = 3 := reach_step (f_eq_of_mul (m := 29) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 29) (by norm_num : 29 ≤ 31))) reach_31
private theorem reach_457 : ∃ k : ℕ, f^[k] 457 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 61) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 61)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 61)))) reach_61
private theorem reach_461 : ∃ k : ℕ, f^[k] 461 = 3 := reach_step (f_eq_of_mul (m := 13) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 71))) reach_71
private theorem reach_463 : ∃ k : ℕ, f^[k] 463 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 103) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 103)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 103)))) reach_103
private theorem reach_479 : ∃ k : ℕ, f^[k] 479 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 137) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 137))) reach_137
private theorem reach_487 : ∃ k : ℕ, f^[k] 487 = 3 := reach_step (f_eq_of_mul (m := 75) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 25 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))))) reach_13
private theorem reach_499 : ∃ k : ℕ, f^[k] 499 = 3 := reach_step (f_eq_of_mul (m := 27) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 37)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 37)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 37))))) reach_37
private theorem reach_503 : ∃ k : ℕ, f^[k] 503 = 3 := reach_step (f_eq_of_mul (m := 19) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 53))) reach_53
private theorem reach_521 : ∃ k : ℕ, f^[k] 521 = 3 := reach_step (f_eq_of_mul (m := 7) (q := 149) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 149))) reach_149
private theorem reach_523 : ∃ k : ℕ, f^[k] 523 = 3 := reach_step (f_eq_of_mul (m := 3) (q := 349) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 349))) reach_349
private theorem reach_541 : ∃ k : ℕ, f^[k] 541 = 3 := reach_step (f_eq_of_mul (m := 57) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 19 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 19)))) reach_19
private theorem reach_547 : ∃ k : ℕ, f^[k] 547 = 3 := reach_step (f_eq_of_mul (m := 15) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 73)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 73)))) reach_73
private theorem reach_557 : ∃ k : ℕ, f^[k] 557 = 3 := reach_step (f_eq_of_mul (m := 5) (q := 223) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 223))) reach_223
private theorem reach_569 : ∃ k : ℕ, f^[k] 569 = 3 := reach_step (f_eq_of_mul (m := 17) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 17) (by norm_num : 17 ≤ 67))) reach_67
private theorem reach_571 : ∃ k : ℕ, f^[k] 571 = 3 := reach_step (f_eq_of_mul (m := 9) (q := 127) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 127)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 127)))) reach_127
private theorem reach_577 : ∃ k : ℕ, f^[k] 577 = 3 := reach_step (f_eq_of_mul (m := 105) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 35 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 11))))) reach_11
private theorem reach_599 : ∃ k : ℕ, f^[k] 599 = 3 := reach_step (f_eq_of_mul (m := 11) (q := 109) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 109))) reach_109
private theorem block_2_31 (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ 31) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd (by norm_num) hc
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_7
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_13
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_17
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_19
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_31
private theorem block_32_61 (p : ℕ) (hlo : 32 ≤ p) (hhi : p ≤ 61) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_37
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_43
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_47
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_59
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_61
private theorem block_62_91 (p : ℕ) (hlo : 62 ≤ p) (hhi : p ≤ 91) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_67
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_71
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_73
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_79
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_92_121 (p : ℕ) (hlo : 92 ≤ p) (hhi : p ≤ 121) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_97
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_101
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_103
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_107
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_109
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
private theorem block_122_151 (p : ℕ) (hlo : 122 ≤ p) (hhi : p ≤ 151) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_127
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_137
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_139
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_149
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_151
private theorem block_152_181 (p : ℕ) (hlo : 152 ≤ p) (hhi : p ≤ 181) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_157
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_163
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_167
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_181
private theorem block_182_211 (p : ℕ) (hlo : 182 ≤ p) (hhi : p ≤ 211) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_193
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_197
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_199
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_211
private theorem block_212_241 (p : ℕ) (hlo : 212 ≤ p) (hhi : p ≤ 241) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_223
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_227
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_229
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_241
private theorem block_242_271 (p : ℕ) (hlo : 242 ≤ p) (hhi : p ≤ 271) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_257
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_263
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_269
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_271
private theorem block_272_301 (p : ℕ) (hlo : 272 ≤ p) (hhi : p ≤ 301) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_277
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_283
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_302_331 (p : ℕ) (hlo : 302 ≤ p) (hhi : p ≤ 331) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_307
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_311
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_313
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_317
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_331
private theorem block_332_361 (p : ℕ) (hlo : 332 ≤ p) (hhi : p ≤ 361) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_337
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_347
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_349
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_353
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
private theorem block_362_391 (p : ℕ) (hlo : 362 ≤ p) (hhi : p ≤ 391) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_367
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_373
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_379
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_383
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_389
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private theorem block_392_421 (p : ℕ) (hlo : 392 ≤ p) (hhi : p ≤ 421) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_397
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_401
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_409
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_421
private theorem block_422_451 (p : ℕ) (hlo : 422 ≤ p) (hhi : p ≤ 451) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_433
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_439
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_449
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
private theorem block_452_481 (p : ℕ) (hlo : 452 ≤ p) (hhi : p ≤ 481) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_457
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_461
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_463
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_467
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_479
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
private theorem block_482_511 (p : ℕ) (hlo : 482 ≤ p) (hhi : p ≤ 511) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_487
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_499
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_503
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_512_541 (p : ℕ) (hlo : 512 ≤ p) (hhi : p ≤ 541) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_521
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_523
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_541
private theorem block_542_571 (p : ℕ) (hlo : 542 ≤ p) (hhi : p ≤ 571) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_547
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_557
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_563
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_569
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_571
private theorem block_572_600 (p : ℕ) (hlo : 572 ≤ p) (hhi : p ≤ 600) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  interval_cases p
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_577
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_587
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by norm_num) hc
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 5) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
  · exact reach_599
  · exact absurd hp (not_prime_of_fac (d := 2) (by norm_num) (by norm_num) (by norm_num))
private theorem reach_of_le (p : ℕ) (hle : p ≤ 600) (hp : p.Prime) (hc : ¬ (2 * p + 1).Prime) :
    ∃ k : ℕ, f^[k] p = 3 := by
  have hge := hp.two_le
  rcases Nat.lt_or_ge p 32 with h | h
  · exact block_2_31 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 62 with h | h
  · exact block_32_61 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 92 with h | h
  · exact block_62_91 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 122 with h | h
  · exact block_92_121 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 152 with h | h
  · exact block_122_151 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 182 with h | h
  · exact block_152_181 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 212 with h | h
  · exact block_182_211 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 242 with h | h
  · exact block_212_241 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 272 with h | h
  · exact block_242_271 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 302 with h | h
  · exact block_272_301 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 332 with h | h
  · exact block_302_331 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 362 with h | h
  · exact block_332_361 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 392 with h | h
  · exact block_362_391 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 422 with h | h
  · exact block_392_421 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 452 with h | h
  · exact block_422_451 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 482 with h | h
  · exact block_452_481 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 512 with h | h
  · exact block_482_511 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 542 with h | h
  · exact block_512_541 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  rcases Nat.lt_or_ge p 572 with h | h
  · exact block_542_571 p (by omega) (Nat.lt_succ_iff.mp h) hp hc
  exact block_572_600 p (by omega) hle hp hc

def H1 : Prop := ∀ p : ℕ, p ≤ 600 → p.Prime → ¬ (2 * p + 1).Prime → ∃ k : ℕ, f^[k] p = 3
def H2 : Prop := ∀ p : ℕ, 600 < p → p.Prime → ¬ (2 * p + 1).Prime → ∃ k : ℕ, f^[k] p = 3

theorem H1_holds : H1 := fun p hle hp hc => reach_of_le p hle hp hc

theorem main : H1 → H2 → OMA.R_oeis_a380609_R1.H2 := by
  intro h1 h2 p hp hc
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p h hp hc
  · exact h1 p h hp hc

end OMA.R_oeis_a380609_R1_H2_R1
