import OMAReductions.R_oeis_a269304_R4
import Mathlib

/-! Threshold split for H1 of oeis-a269304.R4 at n = 200 (all 100 even n ≤ 200 merge with orbit of 1). -/

namespace OMA.R_oeis_a269304_R4_H1_R1

open OMA.S_oeis_a269304

private lemma gpf_mul_le {a b q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a.primeFactors.sup id ≤ q) (h2 : b.primeFactors.sup id ≤ q) :
    (a * b).primeFactors.sup id ≤ q := by
  rw [Nat.primeFactors_mul ha hb, Finset.sup_union]
  exact sup_le h1 h2

private lemma gpf_prime_le {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) :
    p.primeFactors.sup id ≤ q := by
  rw [hp.primeFactors, Finset.sup_singleton]
  exact hpq

private lemma step_eq_of_mul {n m q y : ℕ} (hnm : n = m * q) (hm : m ≠ 0) (hq : q.Prime)
    (hle : m.primeFactors.sup id ≤ q) (hy : n + n / q + 1 = y) : step n = y := by
  have hsup : n.primeFactors.sup id = q := by
    rw [hnm]
    apply le_antisymm
    · exact gpf_mul_le hm hq.ne_zero hle (gpf_prime_le hq le_rfl)
    · exact Finset.le_sup (f := id)
        (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q m, mul_ne_zero hm hq.ne_zero⟩)
  have hmax : max 1 (n.primeFactors.sup id) = q := by
    rw [hsup]; exact max_eq_right (le_trans (by norm_num) hq.two_le)
  unfold step; rw [hmax, hy]

private lemma iter_succ_eq {a b c k : ℕ} (h1 : step^[k] a = b) (h2 : step b = c) :
    step^[k + 1] a = c := by
  rw [Function.iterate_succ_apply', h1, h2]

private theorem traj1_0 : step^[0] 1 = 1 := rfl
private theorem traj1_1 : step^[1] 1 = 3 := iter_succ_eq traj1_0 (by unfold step; simp)
private theorem traj1_2 : step^[2] 1 = 5 := iter_succ_eq traj1_1 (step_eq_of_mul (m := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 3) (by norm_num : 3 + 3 / 3 + 1 = 5))
private theorem traj1_3 : step^[3] 1 = 7 := iter_succ_eq traj1_2 (step_eq_of_mul (m := 1) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 5) (by norm_num : 5 + 5 / 5 + 1 = 7))
private theorem traj1_4 : step^[4] 1 = 9 := iter_succ_eq traj1_3 (step_eq_of_mul (m := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 7) (by norm_num : 7 + 7 / 7 + 1 = 9))
private theorem traj1_5 : step^[5] 1 = 13 := iter_succ_eq traj1_4 (step_eq_of_mul (m := 3) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (by norm_num : 9 + 9 / 3 + 1 = 13))
private theorem traj1_6 : step^[6] 1 = 15 := iter_succ_eq traj1_5 (step_eq_of_mul (m := 1) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 13) (by norm_num : 13 + 13 / 13 + 1 = 15))
private theorem traj1_7 : step^[7] 1 = 19 := iter_succ_eq traj1_6 (step_eq_of_mul (m := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (by norm_num : 15 + 15 / 5 + 1 = 19))
private theorem traj1_8 : step^[8] 1 = 21 := iter_succ_eq traj1_7 (step_eq_of_mul (m := 1) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 19) (by norm_num : 19 + 19 / 19 + 1 = 21))
private theorem traj1_9 : step^[9] 1 = 25 := iter_succ_eq traj1_8 (step_eq_of_mul (m := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (by norm_num : 21 + 21 / 7 + 1 = 25))
private theorem traj1_10 : step^[10] 1 = 31 := iter_succ_eq traj1_9 (step_eq_of_mul (m := 5) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)) (by norm_num : 25 + 25 / 5 + 1 = 31))
private theorem traj1_11 : step^[11] 1 = 33 := iter_succ_eq traj1_10 (step_eq_of_mul (m := 1) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 31) (by norm_num : 31 + 31 / 31 + 1 = 33))
private theorem traj1_12 : step^[12] 1 = 37 := iter_succ_eq traj1_11 (step_eq_of_mul (m := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (by norm_num : 33 + 33 / 11 + 1 = 37))
private theorem traj1_13 : step^[13] 1 = 39 := iter_succ_eq traj1_12 (step_eq_of_mul (m := 1) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 37) (by norm_num : 37 + 37 / 37 + 1 = 39))
private theorem traj1_14 : step^[14] 1 = 43 := iter_succ_eq traj1_13 (step_eq_of_mul (m := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (by norm_num : 39 + 39 / 13 + 1 = 43))
private theorem traj1_15 : step^[15] 1 = 45 := iter_succ_eq traj1_14 (step_eq_of_mul (m := 1) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 43) (by norm_num : 43 + 43 / 43 + 1 = 45))
private theorem traj1_16 : step^[16] 1 = 55 := iter_succ_eq traj1_15 (step_eq_of_mul (m := 9) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))) (by norm_num : 45 + 45 / 5 + 1 = 55))
private theorem traj1_17 : step^[17] 1 = 61 := iter_succ_eq traj1_16 (step_eq_of_mul (m := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11)) (by norm_num : 55 + 55 / 11 + 1 = 61))
private theorem traj1_18 : step^[18] 1 = 63 := iter_succ_eq traj1_17 (step_eq_of_mul (m := 1) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 61) (by norm_num : 61 + 61 / 61 + 1 = 63))
private theorem traj1_19 : step^[19] 1 = 73 := iter_succ_eq traj1_18 (step_eq_of_mul (m := 9) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7))) (by norm_num : 63 + 63 / 7 + 1 = 73))
private theorem traj1_20 : step^[20] 1 = 75 := iter_succ_eq traj1_19 (step_eq_of_mul (m := 1) (q := 73) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 73) (by norm_num : 73 + 73 / 73 + 1 = 75))
private theorem traj1_21 : step^[21] 1 = 91 := iter_succ_eq traj1_20 (step_eq_of_mul (m := 15) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5))) (by norm_num : 75 + 75 / 5 + 1 = 91))
private theorem traj1_22 : step^[22] 1 = 99 := iter_succ_eq traj1_21 (step_eq_of_mul (m := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13)) (by norm_num : 91 + 91 / 13 + 1 = 99))
private theorem traj1_23 : step^[23] 1 = 109 := iter_succ_eq traj1_22 (step_eq_of_mul (m := 9) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11))) (by norm_num : 99 + 99 / 11 + 1 = 109))
private theorem traj1_24 : step^[24] 1 = 111 := iter_succ_eq traj1_23 (step_eq_of_mul (m := 1) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 109) (by norm_num : 109 + 109 / 109 + 1 = 111))
private theorem traj1_25 : step^[25] 1 = 115 := iter_succ_eq traj1_24 (step_eq_of_mul (m := 3) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 37)) (by norm_num : 111 + 111 / 37 + 1 = 115))
private theorem traj1_26 : step^[26] 1 = 121 := iter_succ_eq traj1_25 (step_eq_of_mul (m := 5) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 23)) (by norm_num : 115 + 115 / 23 + 1 = 121))
private theorem traj1_27 : step^[27] 1 = 133 := iter_succ_eq traj1_26 (step_eq_of_mul (m := 11) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 11)) (by norm_num : 121 + 121 / 11 + 1 = 133))
private theorem traj1_28 : step^[28] 1 = 141 := iter_succ_eq traj1_27 (step_eq_of_mul (m := 7) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 19)) (by norm_num : 133 + 133 / 19 + 1 = 141))
private theorem traj1_29 : step^[29] 1 = 145 := iter_succ_eq traj1_28 (step_eq_of_mul (m := 3) (q := 47) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 47)) (by norm_num : 141 + 141 / 47 + 1 = 145))
private theorem traj1_30 : step^[30] 1 = 151 := iter_succ_eq traj1_29 (step_eq_of_mul (m := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 29)) (by norm_num : 145 + 145 / 29 + 1 = 151))
private theorem traj1_31 : step^[31] 1 = 153 := iter_succ_eq traj1_30 (step_eq_of_mul (m := 1) (q := 151) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 151) (by norm_num : 151 + 151 / 151 + 1 = 153))
private theorem traj1_32 : step^[32] 1 = 163 := iter_succ_eq traj1_31 (step_eq_of_mul (m := 9) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17))) (by norm_num : 153 + 153 / 17 + 1 = 163))
private theorem traj1_33 : step^[33] 1 = 165 := iter_succ_eq traj1_32 (step_eq_of_mul (m := 1) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 163) (by norm_num : 163 + 163 / 163 + 1 = 165))
private theorem traj1_34 : step^[34] 1 = 181 := iter_succ_eq traj1_33 (step_eq_of_mul (m := 15) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11))) (by norm_num : 165 + 165 / 11 + 1 = 181))
private theorem traj1_35 : step^[35] 1 = 183 := iter_succ_eq traj1_34 (step_eq_of_mul (m := 1) (q := 181) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 181) (by norm_num : 181 + 181 / 181 + 1 = 183))
private theorem traj1_36 : step^[36] 1 = 187 := iter_succ_eq traj1_35 (step_eq_of_mul (m := 3) (q := 61) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 61)) (by norm_num : 183 + 183 / 61 + 1 = 187))
private theorem traj1_37 : step^[37] 1 = 199 := iter_succ_eq traj1_36 (step_eq_of_mul (m := 11) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 11) (by norm_num : 11 ≤ 17)) (by norm_num : 187 + 187 / 17 + 1 = 199))
private theorem traj1_38 : step^[38] 1 = 201 := iter_succ_eq traj1_37 (step_eq_of_mul (m := 1) (q := 199) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 199) (by norm_num : 199 + 199 / 199 + 1 = 201))
private theorem traj1_39 : step^[39] 1 = 205 := iter_succ_eq traj1_38 (step_eq_of_mul (m := 3) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 67)) (by norm_num : 201 + 201 / 67 + 1 = 205))
private theorem traj1_40 : step^[40] 1 = 211 := iter_succ_eq traj1_39 (step_eq_of_mul (m := 5) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 41)) (by norm_num : 205 + 205 / 41 + 1 = 211))
private theorem traj1_41 : step^[41] 1 = 213 := iter_succ_eq traj1_40 (step_eq_of_mul (m := 1) (q := 211) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 211) (by norm_num : 211 + 211 / 211 + 1 = 213))
private theorem traj1_42 : step^[42] 1 = 217 := iter_succ_eq traj1_41 (step_eq_of_mul (m := 3) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 71)) (by norm_num : 213 + 213 / 71 + 1 = 217))
private theorem traj1_43 : step^[43] 1 = 225 := iter_succ_eq traj1_42 (step_eq_of_mul (m := 7) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 31)) (by norm_num : 217 + 217 / 31 + 1 = 225))
private theorem traj1_44 : step^[44] 1 = 271 := iter_succ_eq traj1_43 (step_eq_of_mul (m := 45) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 15 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))) (by norm_num : 225 + 225 / 5 + 1 = 271))
private theorem traj1_45 : step^[45] 1 = 273 := iter_succ_eq traj1_44 (step_eq_of_mul (m := 1) (q := 271) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 271) (by norm_num : 271 + 271 / 271 + 1 = 273))
private theorem traj1_46 : step^[46] 1 = 295 := iter_succ_eq traj1_45 (step_eq_of_mul (m := 21) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13))) (by norm_num : 273 + 273 / 13 + 1 = 295))
private theorem traj1_47 : step^[47] 1 = 301 := iter_succ_eq traj1_46 (step_eq_of_mul (m := 5) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 59)) (by norm_num : 295 + 295 / 59 + 1 = 301))
private theorem traj1_48 : step^[48] 1 = 309 := iter_succ_eq traj1_47 (step_eq_of_mul (m := 7) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 43)) (by norm_num : 301 + 301 / 43 + 1 = 309))
private theorem traj1_49 : step^[49] 1 = 313 := iter_succ_eq traj1_48 (step_eq_of_mul (m := 3) (q := 103) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 103)) (by norm_num : 309 + 309 / 103 + 1 = 313))
private theorem traj1_50 : step^[50] 1 = 315 := iter_succ_eq traj1_49 (step_eq_of_mul (m := 1) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 313) (by norm_num : 313 + 313 / 313 + 1 = 315))
private theorem traj1_51 : step^[51] 1 = 361 := iter_succ_eq traj1_50 (step_eq_of_mul (m := 45) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 15 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7)))) (by norm_num : 315 + 315 / 7 + 1 = 361))
private theorem traj1_52 : step^[52] 1 = 381 := iter_succ_eq traj1_51 (step_eq_of_mul (m := 19) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 19) (by norm_num : 19 ≤ 19)) (by norm_num : 361 + 361 / 19 + 1 = 381))
private theorem merge_2 : ∃ i j : ℕ, (step^[i]) 2 = (step^[j]) 1 := by
  have h0 : step^[0] 2 = 2 := rfl
  have h1 : step^[1] 2 = 4 := iter_succ_eq h0 (step_eq_of_mul (m := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 2) (by norm_num : 2 + 2 / 2 + 1 = 4))
  have h2 : step^[2] 2 = 7 := iter_succ_eq h1 (step_eq_of_mul (m := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (by norm_num : 4 + 4 / 2 + 1 = 7))
  exact ⟨2, 3, Eq.trans h2 traj1_3.symm⟩
private theorem merge_4 : ∃ i j : ℕ, (step^[i]) 4 = (step^[j]) 1 := by
  have h0 : step^[0] 4 = 4 := rfl
  have h1 : step^[1] 4 = 7 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (by norm_num : 4 + 4 / 2 + 1 = 7))
  exact ⟨1, 3, Eq.trans h1 traj1_3.symm⟩
private theorem merge_6 : ∃ i j : ℕ, (step^[i]) 6 = (step^[j]) 1 := by
  have h0 : step^[0] 6 = 6 := rfl
  have h1 : step^[1] 6 = 9 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (by norm_num : 6 + 6 / 3 + 1 = 9))
  exact ⟨1, 4, Eq.trans h1 traj1_4.symm⟩
private theorem merge_8 : ∃ i j : ℕ, (step^[i]) 8 = (step^[j]) 1 := by
  have h0 : step^[0] 8 = 8 := rfl
  have h1 : step^[1] 8 = 13 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2))) (by norm_num : 8 + 8 / 2 + 1 = 13))
  exact ⟨1, 5, Eq.trans h1 traj1_5.symm⟩
private theorem merge_10 : ∃ i j : ℕ, (step^[i]) 10 = (step^[j]) 1 := by
  have h0 : step^[0] 10 = 10 := rfl
  have h1 : step^[1] 10 = 13 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (by norm_num : 10 + 10 / 5 + 1 = 13))
  exact ⟨1, 5, Eq.trans h1 traj1_5.symm⟩
private theorem merge_12 : ∃ i j : ℕ, (step^[i]) 12 = (step^[j]) 1 := by
  have h0 : step^[0] 12 = 12 := rfl
  have h1 : step^[1] 12 = 17 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3))) (by norm_num : 12 + 12 / 3 + 1 = 17))
  have h2 : step^[2] 12 = 19 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 17) (by norm_num : 17 + 17 / 17 + 1 = 19))
  exact ⟨2, 7, Eq.trans h2 traj1_7.symm⟩
private theorem merge_14 : ∃ i j : ℕ, (step^[i]) 14 = (step^[j]) 1 := by
  have h0 : step^[0] 14 = 14 := rfl
  have h1 : step^[1] 14 = 17 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (by norm_num : 14 + 14 / 7 + 1 = 17))
  have h2 : step^[2] 14 = 19 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 17) (by norm_num : 17 + 17 / 17 + 1 = 19))
  exact ⟨2, 7, Eq.trans h2 traj1_7.symm⟩
private theorem merge_16 : ∃ i j : ℕ, (step^[i]) 16 = (step^[j]) 1 := by
  have h0 : step^[0] 16 = 16 := rfl
  have h1 : step^[1] 16 = 25 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)))) (by norm_num : 16 + 16 / 2 + 1 = 25))
  exact ⟨1, 9, Eq.trans h1 traj1_9.symm⟩
private theorem merge_18 : ∃ i j : ℕ, (step^[i]) 18 = (step^[j]) 1 := by
  have h0 : step^[0] 18 = 18 := rfl
  have h1 : step^[1] 18 = 25 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3))) (by norm_num : 18 + 18 / 3 + 1 = 25))
  exact ⟨1, 9, Eq.trans h1 traj1_9.symm⟩
private theorem merge_20 : ∃ i j : ℕ, (step^[i]) 20 = (step^[j]) 1 := by
  have h0 : step^[0] 20 = 20 := rfl
  have h1 : step^[1] 20 = 25 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5))) (by norm_num : 20 + 20 / 5 + 1 = 25))
  exact ⟨1, 9, Eq.trans h1 traj1_9.symm⟩
private theorem merge_22 : ∃ i j : ℕ, (step^[i]) 22 = (step^[j]) 1 := by
  have h0 : step^[0] 22 = 22 := rfl
  have h1 : step^[1] 22 = 25 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (by norm_num : 22 + 22 / 11 + 1 = 25))
  exact ⟨1, 9, Eq.trans h1 traj1_9.symm⟩
private theorem merge_24 : ∃ i j : ℕ, (step^[i]) 24 = (step^[j]) 1 := by
  have h0 : step^[0] 24 = 24 := rfl
  have h1 : step^[1] 24 = 33 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)))) (by norm_num : 24 + 24 / 3 + 1 = 33))
  exact ⟨1, 11, Eq.trans h1 traj1_11.symm⟩
private theorem merge_26 : ∃ i j : ℕ, (step^[i]) 26 = (step^[j]) 1 := by
  have h0 : step^[0] 26 = 26 := rfl
  have h1 : step^[1] 26 = 29 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (by norm_num : 26 + 26 / 13 + 1 = 29))
  have h2 : step^[2] 26 = 31 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 29) (by norm_num : 29 + 29 / 29 + 1 = 31))
  exact ⟨2, 10, Eq.trans h2 traj1_10.symm⟩
private theorem merge_28 : ∃ i j : ℕ, (step^[i]) 28 = (step^[j]) 1 := by
  have h0 : step^[0] 28 = 28 := rfl
  have h1 : step^[1] 28 = 33 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7))) (by norm_num : 28 + 28 / 7 + 1 = 33))
  exact ⟨1, 11, Eq.trans h1 traj1_11.symm⟩
private theorem merge_30 : ∃ i j : ℕ, (step^[i]) 30 = (step^[j]) 1 := by
  have h0 : step^[0] 30 = 30 := rfl
  have h1 : step^[1] 30 = 37 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))) (by norm_num : 30 + 30 / 5 + 1 = 37))
  exact ⟨1, 12, Eq.trans h1 traj1_12.symm⟩
private theorem merge_32 : ∃ i j : ℕ, (step^[i]) 32 = (step^[j]) 1 := by
  have h0 : step^[0] 32 = 32 := rfl
  have h1 : step^[1] 32 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 16) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2))))) (by norm_num : 32 + 32 / 2 + 1 = 49))
  have h2 : step^[2] 32 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 32 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_34 : ∃ i j : ℕ, (step^[i]) 34 = (step^[j]) 1 := by
  have h0 : step^[0] 34 = 34 := rfl
  have h1 : step^[1] 34 = 37 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (by norm_num : 34 + 34 / 17 + 1 = 37))
  exact ⟨1, 12, Eq.trans h1 traj1_12.symm⟩
private theorem merge_36 : ∃ i j : ℕ, (step^[i]) 36 = (step^[j]) 1 := by
  have h0 : step^[0] 36 = 36 := rfl
  have h1 : step^[1] 36 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 12) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))) (by norm_num : 36 + 36 / 3 + 1 = 49))
  have h2 : step^[2] 36 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 36 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_38 : ∃ i j : ℕ, (step^[i]) 38 = (step^[j]) 1 := by
  have h0 : step^[0] 38 = 38 := rfl
  have h1 : step^[1] 38 = 41 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (by norm_num : 38 + 38 / 19 + 1 = 41))
  have h2 : step^[2] 38 = 43 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 41) (by norm_num : 41 + 41 / 41 + 1 = 43))
  exact ⟨2, 14, Eq.trans h2 traj1_14.symm⟩
private theorem merge_40 : ∃ i j : ℕ, (step^[i]) 40 = (step^[j]) 1 := by
  have h0 : step^[0] 40 = 40 := rfl
  have h1 : step^[1] 40 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)))) (by norm_num : 40 + 40 / 5 + 1 = 49))
  have h2 : step^[2] 40 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 40 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_42 : ∃ i j : ℕ, (step^[i]) 42 = (step^[j]) 1 := by
  have h0 : step^[0] 42 = 42 := rfl
  have h1 : step^[1] 42 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7))) (by norm_num : 42 + 42 / 7 + 1 = 49))
  have h2 : step^[2] 42 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 42 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_44 : ∃ i j : ℕ, (step^[i]) 44 = (step^[j]) 1 := by
  have h0 : step^[0] 44 = 44 := rfl
  have h1 : step^[1] 44 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11))) (by norm_num : 44 + 44 / 11 + 1 = 49))
  have h2 : step^[2] 44 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 44 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_46 : ∃ i j : ℕ, (step^[i]) 46 = (step^[j]) 1 := by
  have h0 : step^[0] 46 = 46 := rfl
  have h1 : step^[1] 46 = 49 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)) (by norm_num : 46 + 46 / 23 + 1 = 49))
  have h2 : step^[2] 46 = 57 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)) (by norm_num : 49 + 49 / 7 + 1 = 57))
  have h3 : step^[3] 46 = 61 := iter_succ_eq h2 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨3, 17, Eq.trans h3 traj1_17.symm⟩
private theorem merge_48 : ∃ i j : ℕ, (step^[i]) 48 = (step^[j]) 1 := by
  have h0 : step^[0] 48 = 48 := rfl
  have h1 : step^[1] 48 = 65 := iter_succ_eq h0 (step_eq_of_mul (m := 16) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3))))) (by norm_num : 48 + 48 / 3 + 1 = 65))
  have h2 : step^[2] 48 = 71 := iter_succ_eq h1 (step_eq_of_mul (m := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (by norm_num : 65 + 65 / 13 + 1 = 71))
  have h3 : step^[3] 48 = 73 := iter_succ_eq h2 (step_eq_of_mul (m := 1) (q := 71) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 71) (by norm_num : 71 + 71 / 71 + 1 = 73))
  exact ⟨3, 19, Eq.trans h3 traj1_19.symm⟩
private theorem merge_50 : ∃ i j : ℕ, (step^[i]) 50 = (step^[j]) 1 := by
  have h0 : step^[0] 50 = 50 := rfl
  have h1 : step^[1] 50 = 61 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5))) (by norm_num : 50 + 50 / 5 + 1 = 61))
  exact ⟨1, 17, Eq.trans h1 traj1_17.symm⟩
private theorem merge_52 : ∃ i j : ℕ, (step^[i]) 52 = (step^[j]) 1 := by
  have h0 : step^[0] 52 = 52 := rfl
  have h1 : step^[1] 52 = 57 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13))) (by norm_num : 52 + 52 / 13 + 1 = 57))
  have h2 : step^[2] 52 = 61 := iter_succ_eq h1 (step_eq_of_mul (m := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19)) (by norm_num : 57 + 57 / 19 + 1 = 61))
  exact ⟨2, 17, Eq.trans h2 traj1_17.symm⟩
private theorem merge_54 : ∃ i j : ℕ, (step^[i]) 54 = (step^[j]) 1 := by
  have h0 : step^[0] 54 = 54 := rfl
  have h1 : step^[1] 54 = 73 := iter_succ_eq h0 (step_eq_of_mul (m := 18) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))) (by norm_num : 54 + 54 / 3 + 1 = 73))
  exact ⟨1, 19, Eq.trans h1 traj1_19.symm⟩
private theorem merge_56 : ∃ i j : ℕ, (step^[i]) 56 = (step^[j]) 1 := by
  have h0 : step^[0] 56 = 56 := rfl
  have h1 : step^[1] 56 = 65 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)))) (by norm_num : 56 + 56 / 7 + 1 = 65))
  have h2 : step^[2] 56 = 71 := iter_succ_eq h1 (step_eq_of_mul (m := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (by norm_num : 65 + 65 / 13 + 1 = 71))
  have h3 : step^[3] 56 = 73 := iter_succ_eq h2 (step_eq_of_mul (m := 1) (q := 71) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 71) (by norm_num : 71 + 71 / 71 + 1 = 73))
  exact ⟨3, 19, Eq.trans h3 traj1_19.symm⟩
private theorem merge_58 : ∃ i j : ℕ, (step^[i]) 58 = (step^[j]) 1 := by
  have h0 : step^[0] 58 = 58 := rfl
  have h1 : step^[1] 58 = 61 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 29)) (by norm_num : 58 + 58 / 29 + 1 = 61))
  exact ⟨1, 17, Eq.trans h1 traj1_17.symm⟩
private theorem merge_60 : ∃ i j : ℕ, (step^[i]) 60 = (step^[j]) 1 := by
  have h0 : step^[0] 60 = 60 := rfl
  have h1 : step^[1] 60 = 73 := iter_succ_eq h0 (step_eq_of_mul (m := 12) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)))) (by norm_num : 60 + 60 / 5 + 1 = 73))
  exact ⟨1, 19, Eq.trans h1 traj1_19.symm⟩
private theorem merge_62 : ∃ i j : ℕ, (step^[i]) 62 = (step^[j]) 1 := by
  have h0 : step^[0] 62 = 62 := rfl
  have h1 : step^[1] 62 = 65 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 31)) (by norm_num : 62 + 62 / 31 + 1 = 65))
  have h2 : step^[2] 62 = 71 := iter_succ_eq h1 (step_eq_of_mul (m := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (by norm_num : 65 + 65 / 13 + 1 = 71))
  have h3 : step^[3] 62 = 73 := iter_succ_eq h2 (step_eq_of_mul (m := 1) (q := 71) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 71) (by norm_num : 71 + 71 / 71 + 1 = 73))
  exact ⟨3, 19, Eq.trans h3 traj1_19.symm⟩
private theorem merge_64 : ∃ i j : ℕ, (step^[i]) 64 = (step^[j]) 1 := by
  have h0 : step^[0] 64 = 64 := rfl
  have h1 : step^[1] 64 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 32) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 16 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)))))) (by norm_num : 64 + 64 / 2 + 1 = 97))
  have h2 : step^[2] 64 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_66 : ∃ i j : ℕ, (step^[i]) 66 = (step^[j]) 1 := by
  have h0 : step^[0] 66 = 66 := rfl
  have h1 : step^[1] 66 = 73 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11))) (by norm_num : 66 + 66 / 11 + 1 = 73))
  exact ⟨1, 19, Eq.trans h1 traj1_19.symm⟩
private theorem merge_68 : ∃ i j : ℕ, (step^[i]) 68 = (step^[j]) 1 := by
  have h0 : step^[0] 68 = 68 := rfl
  have h1 : step^[1] 68 = 73 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17))) (by norm_num : 68 + 68 / 17 + 1 = 73))
  exact ⟨1, 19, Eq.trans h1 traj1_19.symm⟩
private theorem merge_70 : ∃ i j : ℕ, (step^[i]) 70 = (step^[j]) 1 := by
  have h0 : step^[0] 70 = 70 := rfl
  have h1 : step^[1] 70 = 81 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7))) (by norm_num : 70 + 70 / 7 + 1 = 81))
  have h2 : step^[2] 70 = 109 := iter_succ_eq h1 (step_eq_of_mul (m := 27) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))) (by norm_num : 81 + 81 / 3 + 1 = 109))
  exact ⟨2, 23, Eq.trans h2 traj1_23.symm⟩
private theorem merge_72 : ∃ i j : ℕ, (step^[i]) 72 = (step^[j]) 1 := by
  have h0 : step^[0] 72 = 72 := rfl
  have h1 : step^[1] 72 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 24) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 12 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3))))) (by norm_num : 72 + 72 / 3 + 1 = 97))
  have h2 : step^[2] 72 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_74 : ∃ i j : ℕ, (step^[i]) 74 = (step^[j]) 1 := by
  have h0 : step^[0] 74 = 74 := rfl
  have h1 : step^[1] 74 = 77 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 37)) (by norm_num : 74 + 74 / 37 + 1 = 77))
  have h2 : step^[2] 74 = 85 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 11)) (by norm_num : 77 + 77 / 11 + 1 = 85))
  have h3 : step^[3] 74 = 91 := iter_succ_eq h2 (step_eq_of_mul (m := 5) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17)) (by norm_num : 85 + 85 / 17 + 1 = 91))
  exact ⟨3, 21, Eq.trans h3 traj1_21.symm⟩
private theorem merge_76 : ∃ i j : ℕ, (step^[i]) 76 = (step^[j]) 1 := by
  have h0 : step^[0] 76 = 76 := rfl
  have h1 : step^[1] 76 = 81 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19))) (by norm_num : 76 + 76 / 19 + 1 = 81))
  have h2 : step^[2] 76 = 109 := iter_succ_eq h1 (step_eq_of_mul (m := 27) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))) (by norm_num : 81 + 81 / 3 + 1 = 109))
  exact ⟨2, 23, Eq.trans h2 traj1_23.symm⟩
private theorem merge_78 : ∃ i j : ℕ, (step^[i]) 78 = (step^[j]) 1 := by
  have h0 : step^[0] 78 = 78 := rfl
  have h1 : step^[1] 78 = 85 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13))) (by norm_num : 78 + 78 / 13 + 1 = 85))
  have h2 : step^[2] 78 = 91 := iter_succ_eq h1 (step_eq_of_mul (m := 5) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17)) (by norm_num : 85 + 85 / 17 + 1 = 91))
  exact ⟨2, 21, Eq.trans h2 traj1_21.symm⟩
private theorem merge_80 : ∃ i j : ℕ, (step^[i]) 80 = (step^[j]) 1 := by
  have h0 : step^[0] 80 = 80 := rfl
  have h1 : step^[1] 80 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 16) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5))))) (by norm_num : 80 + 80 / 5 + 1 = 97))
  have h2 : step^[2] 80 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_82 : ∃ i j : ℕ, (step^[i]) 82 = (step^[j]) 1 := by
  have h0 : step^[0] 82 = 82 := rfl
  have h1 : step^[1] 82 = 85 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 41)) (by norm_num : 82 + 82 / 41 + 1 = 85))
  have h2 : step^[2] 82 = 91 := iter_succ_eq h1 (step_eq_of_mul (m := 5) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17)) (by norm_num : 85 + 85 / 17 + 1 = 91))
  exact ⟨2, 21, Eq.trans h2 traj1_21.symm⟩
private theorem merge_84 : ∃ i j : ℕ, (step^[i]) 84 = (step^[j]) 1 := by
  have h0 : step^[0] 84 = 84 := rfl
  have h1 : step^[1] 84 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 12) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)))) (by norm_num : 84 + 84 / 7 + 1 = 97))
  have h2 : step^[2] 84 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_86 : ∃ i j : ℕ, (step^[i]) 86 = (step^[j]) 1 := by
  have h0 : step^[0] 86 = 86 := rfl
  have h1 : step^[1] 86 = 89 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 43)) (by norm_num : 86 + 86 / 43 + 1 = 89))
  have h2 : step^[2] 86 = 91 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 89) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 89) (by norm_num : 89 + 89 / 89 + 1 = 91))
  exact ⟨2, 21, Eq.trans h2 traj1_21.symm⟩
private theorem merge_88 : ∃ i j : ℕ, (step^[i]) 88 = (step^[j]) 1 := by
  have h0 : step^[0] 88 = 88 := rfl
  have h1 : step^[1] 88 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)))) (by norm_num : 88 + 88 / 11 + 1 = 97))
  have h2 : step^[2] 88 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_90 : ∃ i j : ℕ, (step^[i]) 90 = (step^[j]) 1 := by
  have h0 : step^[0] 90 = 90 := rfl
  have h1 : step^[1] 90 = 109 := iter_succ_eq h0 (step_eq_of_mul (m := 18) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)))) (by norm_num : 90 + 90 / 5 + 1 = 109))
  exact ⟨1, 23, Eq.trans h1 traj1_23.symm⟩
private theorem merge_92 : ∃ i j : ℕ, (step^[i]) 92 = (step^[j]) 1 := by
  have h0 : step^[0] 92 = 92 := rfl
  have h1 : step^[1] 92 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23))) (by norm_num : 92 + 92 / 23 + 1 = 97))
  have h2 : step^[2] 92 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_94 : ∃ i j : ℕ, (step^[i]) 94 = (step^[j]) 1 := by
  have h0 : step^[0] 94 = 94 := rfl
  have h1 : step^[1] 94 = 97 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 47) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 47)) (by norm_num : 94 + 94 / 47 + 1 = 97))
  have h2 : step^[2] 94 = 99 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 97) (by norm_num : 97 + 97 / 97 + 1 = 99))
  exact ⟨2, 22, Eq.trans h2 traj1_22.symm⟩
private theorem merge_96 : ∃ i j : ℕ, (step^[i]) 96 = (step^[j]) 1 := by
  have h0 : step^[0] 96 = 96 := rfl
  have h1 : step^[1] 96 = 129 := iter_succ_eq h0 (step_eq_of_mul (m := 32) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 16 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)))))) (by norm_num : 96 + 96 / 3 + 1 = 129))
  have h2 : step^[2] 96 = 133 := iter_succ_eq h1 (step_eq_of_mul (m := 3) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)) (by norm_num : 129 + 129 / 43 + 1 = 133))
  exact ⟨2, 27, Eq.trans h2 traj1_27.symm⟩
private theorem merge_98 : ∃ i j : ℕ, (step^[i]) 98 = (step^[j]) 1 := by
  have h0 : step^[0] 98 = 98 := rfl
  have h1 : step^[1] 98 = 113 := iter_succ_eq h0 (step_eq_of_mul (m := 14) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7))) (by norm_num : 98 + 98 / 7 + 1 = 113))
  have h2 : step^[2] 98 = 115 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 113) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 113) (by norm_num : 113 + 113 / 113 + 1 = 115))
  exact ⟨2, 25, Eq.trans h2 traj1_25.symm⟩
private theorem merge_100 : ∃ i j : ℕ, (step^[i]) 100 = (step^[j]) 1 := by
  have h0 : step^[0] 100 = 100 := rfl
  have h1 : step^[1] 100 = 121 := iter_succ_eq h0 (step_eq_of_mul (m := 20) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 10 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))) (by norm_num : 100 + 100 / 5 + 1 = 121))
  exact ⟨1, 26, Eq.trans h1 traj1_26.symm⟩
private theorem merge_102 : ∃ i j : ℕ, (step^[i]) 102 = (step^[j]) 1 := by
  have h0 : step^[0] 102 = 102 := rfl
  have h1 : step^[1] 102 = 109 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 17))) (by norm_num : 102 + 102 / 17 + 1 = 109))
  exact ⟨1, 23, Eq.trans h1 traj1_23.symm⟩
private theorem merge_104 : ∃ i j : ℕ, (step^[i]) 104 = (step^[j]) 1 := by
  have h0 : step^[0] 104 = 104 := rfl
  have h1 : step^[1] 104 = 113 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)))) (by norm_num : 104 + 104 / 13 + 1 = 113))
  have h2 : step^[2] 104 = 115 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 113) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 113) (by norm_num : 113 + 113 / 113 + 1 = 115))
  exact ⟨2, 25, Eq.trans h2 traj1_25.symm⟩
private theorem merge_106 : ∃ i j : ℕ, (step^[i]) 106 = (step^[j]) 1 := by
  have h0 : step^[0] 106 = 106 := rfl
  have h1 : step^[1] 106 = 109 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 53) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 53)) (by norm_num : 106 + 106 / 53 + 1 = 109))
  exact ⟨1, 23, Eq.trans h1 traj1_23.symm⟩
private theorem merge_108 : ∃ i j : ℕ, (step^[i]) 108 = (step^[j]) 1 := by
  have h0 : step^[0] 108 = 108 := rfl
  have h1 : step^[1] 108 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 36) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 18 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3))))) (by norm_num : 108 + 108 / 3 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_110 : ∃ i j : ℕ, (step^[i]) 110 = (step^[j]) 1 := by
  have h0 : step^[0] 110 = 110 := rfl
  have h1 : step^[1] 110 = 121 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 11))) (by norm_num : 110 + 110 / 11 + 1 = 121))
  exact ⟨1, 26, Eq.trans h1 traj1_26.symm⟩
private theorem merge_112 : ∃ i j : ℕ, (step^[i]) 112 = (step^[j]) 1 := by
  have h0 : step^[0] 112 = 112 := rfl
  have h1 : step^[1] 112 = 129 := iter_succ_eq h0 (step_eq_of_mul (m := 16) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7))))) (by norm_num : 112 + 112 / 7 + 1 = 129))
  have h2 : step^[2] 112 = 133 := iter_succ_eq h1 (step_eq_of_mul (m := 3) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)) (by norm_num : 129 + 129 / 43 + 1 = 133))
  exact ⟨2, 27, Eq.trans h2 traj1_27.symm⟩
private theorem merge_114 : ∃ i j : ℕ, (step^[i]) 114 = (step^[j]) 1 := by
  have h0 : step^[0] 114 = 114 := rfl
  have h1 : step^[1] 114 = 121 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 19))) (by norm_num : 114 + 114 / 19 + 1 = 121))
  exact ⟨1, 26, Eq.trans h1 traj1_26.symm⟩
private theorem merge_116 : ∃ i j : ℕ, (step^[i]) 116 = (step^[j]) 1 := by
  have h0 : step^[0] 116 = 116 := rfl
  have h1 : step^[1] 116 = 121 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 29)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 29))) (by norm_num : 116 + 116 / 29 + 1 = 121))
  exact ⟨1, 26, Eq.trans h1 traj1_26.symm⟩
private theorem merge_118 : ∃ i j : ℕ, (step^[i]) 118 = (step^[j]) 1 := by
  have h0 : step^[0] 118 = 118 := rfl
  have h1 : step^[1] 118 = 121 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 59)) (by norm_num : 118 + 118 / 59 + 1 = 121))
  exact ⟨1, 26, Eq.trans h1 traj1_26.symm⟩
private theorem merge_120 : ∃ i j : ℕ, (step^[i]) 120 = (step^[j]) 1 := by
  have h0 : step^[0] 120 = 120 := rfl
  have h1 : step^[1] 120 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 24) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 12 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))))) (by norm_num : 120 + 120 / 5 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_122 : ∃ i j : ℕ, (step^[i]) 122 = (step^[j]) 1 := by
  have h0 : step^[0] 122 = 122 := rfl
  have h1 : step^[1] 122 = 125 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 61) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 61)) (by norm_num : 122 + 122 / 61 + 1 = 125))
  have h2 : step^[2] 122 = 151 := iter_succ_eq h1 (step_eq_of_mul (m := 25) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5))) (by norm_num : 125 + 125 / 5 + 1 = 151))
  exact ⟨2, 30, Eq.trans h2 traj1_30.symm⟩
private theorem merge_124 : ∃ i j : ℕ, (step^[i]) 124 = (step^[j]) 1 := by
  have h0 : step^[0] 124 = 124 := rfl
  have h1 : step^[1] 124 = 129 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 31)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 31))) (by norm_num : 124 + 124 / 31 + 1 = 129))
  have h2 : step^[2] 124 = 133 := iter_succ_eq h1 (step_eq_of_mul (m := 3) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 43)) (by norm_num : 129 + 129 / 43 + 1 = 133))
  exact ⟨2, 27, Eq.trans h2 traj1_27.symm⟩
private theorem merge_126 : ∃ i j : ℕ, (step^[i]) 126 = (step^[j]) 1 := by
  have h0 : step^[0] 126 = 126 := rfl
  have h1 : step^[1] 126 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 18) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7)))) (by norm_num : 126 + 126 / 7 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_128 : ∃ i j : ℕ, (step^[i]) 128 = (step^[j]) 1 := by
  have h0 : step^[0] 128 = 128 := rfl
  have h1 : step^[1] 128 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 64) (q := 2) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 32 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 16 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 2))))))) (by norm_num : 128 + 128 / 2 + 1 = 193))
  have h2 : step^[2] 128 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 128 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_130 : ∃ i j : ℕ, (step^[i]) 130 = (step^[j]) 1 := by
  have h0 : step^[0] 130 = 130 := rfl
  have h1 : step^[1] 130 = 141 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 130 + 130 / 13 + 1 = 141))
  exact ⟨1, 28, Eq.trans h1 traj1_28.symm⟩
private theorem merge_132 : ∃ i j : ℕ, (step^[i]) 132 = (step^[j]) 1 := by
  have h0 : step^[0] 132 = 132 := rfl
  have h1 : step^[1] 132 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 12) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)))) (by norm_num : 132 + 132 / 11 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_134 : ∃ i j : ℕ, (step^[i]) 134 = (step^[j]) 1 := by
  have h0 : step^[0] 134 = 134 := rfl
  have h1 : step^[1] 134 = 137 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 67) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 67)) (by norm_num : 134 + 134 / 67 + 1 = 137))
  have h2 : step^[2] 134 = 139 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 137) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 137) (by norm_num : 137 + 137 / 137 + 1 = 139))
  have h3 : step^[3] 134 = 141 := iter_succ_eq h2 (step_eq_of_mul (m := 1) (q := 139) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 139) (by norm_num : 139 + 139 / 139 + 1 = 141))
  exact ⟨3, 28, Eq.trans h3 traj1_28.symm⟩
private theorem merge_136 : ∃ i j : ℕ, (step^[i]) 136 = (step^[j]) 1 := by
  have h0 : step^[0] 136 = 136 := rfl
  have h1 : step^[1] 136 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)))) (by norm_num : 136 + 136 / 17 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_138 : ∃ i j : ℕ, (step^[i]) 138 = (step^[j]) 1 := by
  have h0 : step^[0] 138 = 138 := rfl
  have h1 : step^[1] 138 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 23))) (by norm_num : 138 + 138 / 23 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_140 : ∃ i j : ℕ, (step^[i]) 140 = (step^[j]) 1 := by
  have h0 : step^[0] 140 = 140 := rfl
  have h1 : step^[1] 140 = 161 := iter_succ_eq h0 (step_eq_of_mul (m := 20) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 10 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 7)))) (by norm_num : 140 + 140 / 7 + 1 = 161))
  have h2 : step^[2] 140 = 169 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)) (by norm_num : 161 + 161 / 23 + 1 = 169))
  have h3 : step^[3] 140 = 183 := iter_succ_eq h2 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨3, 35, Eq.trans h3 traj1_35.symm⟩
private theorem merge_142 : ∃ i j : ℕ, (step^[i]) 142 = (step^[j]) 1 := by
  have h0 : step^[0] 142 = 142 := rfl
  have h1 : step^[1] 142 = 145 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 71) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 71)) (by norm_num : 142 + 142 / 71 + 1 = 145))
  exact ⟨1, 29, Eq.trans h1 traj1_29.symm⟩
private theorem merge_144 : ∃ i j : ℕ, (step^[i]) 144 = (step^[j]) 1 := by
  have h0 : step^[0] 144 = 144 := rfl
  have h1 : step^[1] 144 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 48) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 24 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 12 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)))))) (by norm_num : 144 + 144 / 3 + 1 = 193))
  have h2 : step^[2] 144 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 144 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_146 : ∃ i j : ℕ, (step^[i]) 146 = (step^[j]) 1 := by
  have h0 : step^[0] 146 = 146 := rfl
  have h1 : step^[1] 146 = 149 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 73) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 73)) (by norm_num : 146 + 146 / 73 + 1 = 149))
  have h2 : step^[2] 146 = 151 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 149) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 149) (by norm_num : 149 + 149 / 149 + 1 = 151))
  exact ⟨2, 30, Eq.trans h2 traj1_30.symm⟩
private theorem merge_148 : ∃ i j : ℕ, (step^[i]) 148 = (step^[j]) 1 := by
  have h0 : step^[0] 148 = 148 := rfl
  have h1 : step^[1] 148 = 153 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 37)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 37))) (by norm_num : 148 + 148 / 37 + 1 = 153))
  exact ⟨1, 31, Eq.trans h1 traj1_31.symm⟩
private theorem merge_150 : ∃ i j : ℕ, (step^[i]) 150 = (step^[j]) 1 := by
  have h0 : step^[0] 150 = 150 := rfl
  have h1 : step^[1] 150 = 181 := iter_succ_eq h0 (step_eq_of_mul (m := 30) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 15 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5)))) (by norm_num : 150 + 150 / 5 + 1 = 181))
  exact ⟨1, 34, Eq.trans h1 traj1_34.symm⟩
private theorem merge_152 : ∃ i j : ℕ, (step^[i]) 152 = (step^[j]) 1 := by
  have h0 : step^[0] 152 = 152 := rfl
  have h1 : step^[1] 152 = 161 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)))) (by norm_num : 152 + 152 / 19 + 1 = 161))
  have h2 : step^[2] 152 = 169 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)) (by norm_num : 161 + 161 / 23 + 1 = 169))
  have h3 : step^[3] 152 = 183 := iter_succ_eq h2 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨3, 35, Eq.trans h3 traj1_35.symm⟩
private theorem merge_154 : ∃ i j : ℕ, (step^[i]) 154 = (step^[j]) 1 := by
  have h0 : step^[0] 154 = 154 := rfl
  have h1 : step^[1] 154 = 169 := iter_succ_eq h0 (step_eq_of_mul (m := 14) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 11))) (by norm_num : 154 + 154 / 11 + 1 = 169))
  have h2 : step^[2] 154 = 183 := iter_succ_eq h1 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨2, 35, Eq.trans h2 traj1_35.symm⟩
private theorem merge_156 : ∃ i j : ℕ, (step^[i]) 156 = (step^[j]) 1 := by
  have h0 : step^[0] 156 = 156 := rfl
  have h1 : step^[1] 156 = 169 := iter_succ_eq h0 (step_eq_of_mul (m := 12) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)))) (by norm_num : 156 + 156 / 13 + 1 = 169))
  have h2 : step^[2] 156 = 183 := iter_succ_eq h1 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨2, 35, Eq.trans h2 traj1_35.symm⟩
private theorem merge_158 : ∃ i j : ℕ, (step^[i]) 158 = (step^[j]) 1 := by
  have h0 : step^[0] 158 = 158 := rfl
  have h1 : step^[1] 158 = 161 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 79) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 79)) (by norm_num : 158 + 158 / 79 + 1 = 161))
  have h2 : step^[2] 158 = 169 := iter_succ_eq h1 (step_eq_of_mul (m := 7) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 23)) (by norm_num : 161 + 161 / 23 + 1 = 169))
  have h3 : step^[3] 158 = 183 := iter_succ_eq h2 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨3, 35, Eq.trans h3 traj1_35.symm⟩
private theorem merge_160 : ∃ i j : ℕ, (step^[i]) 160 = (step^[j]) 1 := by
  have h0 : step^[0] 160 = 160 := rfl
  have h1 : step^[1] 160 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 32) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 16 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)))))) (by norm_num : 160 + 160 / 5 + 1 = 193))
  have h2 : step^[2] 160 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 160 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_162 : ∃ i j : ℕ, (step^[i]) 162 = (step^[j]) 1 := by
  have h0 : step^[0] 162 = 162 := rfl
  have h1 : step^[1] 162 = 217 := iter_succ_eq h0 (step_eq_of_mul (m := 54) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 27 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3))))) (by norm_num : 162 + 162 / 3 + 1 = 217))
  exact ⟨1, 42, Eq.trans h1 traj1_42.symm⟩
private theorem merge_164 : ∃ i j : ℕ, (step^[i]) 164 = (step^[j]) 1 := by
  have h0 : step^[0] 164 = 164 := rfl
  have h1 : step^[1] 164 = 169 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 41) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 41)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 41))) (by norm_num : 164 + 164 / 41 + 1 = 169))
  have h2 : step^[2] 164 = 183 := iter_succ_eq h1 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨2, 35, Eq.trans h2 traj1_35.symm⟩
private theorem merge_166 : ∃ i j : ℕ, (step^[i]) 166 = (step^[j]) 1 := by
  have h0 : step^[0] 166 = 166 := rfl
  have h1 : step^[1] 166 = 169 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 83) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 83)) (by norm_num : 166 + 166 / 83 + 1 = 169))
  have h2 : step^[2] 166 = 183 := iter_succ_eq h1 (step_eq_of_mul (m := 13) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 13) (by norm_num : 13 ≤ 13)) (by norm_num : 169 + 169 / 13 + 1 = 183))
  exact ⟨2, 35, Eq.trans h2 traj1_35.symm⟩
private theorem merge_168 : ∃ i j : ℕ, (step^[i]) 168 = (step^[j]) 1 := by
  have h0 : step^[0] 168 = 168 := rfl
  have h1 : step^[1] 168 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 24) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 12 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 6 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 7))))) (by norm_num : 168 + 168 / 7 + 1 = 193))
  have h2 : step^[2] 168 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 168 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_170 : ∃ i j : ℕ, (step^[i]) 170 = (step^[j]) 1 := by
  have h0 : step^[0] 170 = 170 := rfl
  have h1 : step^[1] 170 = 181 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 17) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 17)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 17))) (by norm_num : 170 + 170 / 17 + 1 = 181))
  exact ⟨1, 34, Eq.trans h1 traj1_34.symm⟩
private theorem merge_172 : ∃ i j : ℕ, (step^[i]) 172 = (step^[j]) 1 := by
  have h0 : step^[0] 172 = 172 := rfl
  have h1 : step^[1] 172 = 177 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 43) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 43)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 43))) (by norm_num : 172 + 172 / 43 + 1 = 177))
  have h2 : step^[2] 172 = 181 := iter_succ_eq h1 (step_eq_of_mul (m := 3) (q := 59) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 59)) (by norm_num : 177 + 177 / 59 + 1 = 181))
  exact ⟨2, 34, Eq.trans h2 traj1_34.symm⟩
private theorem merge_174 : ∃ i j : ℕ, (step^[i]) 174 = (step^[j]) 1 := by
  have h0 : step^[0] 174 = 174 := rfl
  have h1 : step^[1] 174 = 181 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 29) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 29)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 29))) (by norm_num : 174 + 174 / 29 + 1 = 181))
  exact ⟨1, 34, Eq.trans h1 traj1_34.symm⟩
private theorem merge_176 : ∃ i j : ℕ, (step^[i]) 176 = (step^[j]) 1 := by
  have h0 : step^[0] 176 = 176 := rfl
  have h1 : step^[1] 176 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 16) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11))))) (by norm_num : 176 + 176 / 11 + 1 = 193))
  have h2 : step^[2] 176 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 176 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_178 : ∃ i j : ℕ, (step^[i]) 178 = (step^[j]) 1 := by
  have h0 : step^[0] 178 = 178 := rfl
  have h1 : step^[1] 178 = 181 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 89) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 89)) (by norm_num : 178 + 178 / 89 + 1 = 181))
  exact ⟨1, 34, Eq.trans h1 traj1_34.symm⟩
private theorem merge_180 : ∃ i j : ℕ, (step^[i]) 180 = (step^[j]) 1 := by
  have h0 : step^[0] 180 = 180 := rfl
  have h1 : step^[1] 180 = 217 := iter_succ_eq h0 (step_eq_of_mul (m := 36) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 18 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 5))))) (by norm_num : 180 + 180 / 5 + 1 = 217))
  exact ⟨1, 42, Eq.trans h1 traj1_42.symm⟩
private theorem merge_182 : ∃ i j : ℕ, (step^[i]) 182 = (step^[j]) 1 := by
  have h0 : step^[0] 182 = 182 := rfl
  have h1 : step^[1] 182 = 197 := iter_succ_eq h0 (step_eq_of_mul (m := 14) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 13))) (by norm_num : 182 + 182 / 13 + 1 = 197))
  have h2 : step^[2] 182 = 199 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 197) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 197) (by norm_num : 197 + 197 / 197 + 1 = 199))
  exact ⟨2, 37, Eq.trans h2 traj1_37.symm⟩
private theorem merge_184 : ∃ i j : ℕ, (step^[i]) 184 = (step^[j]) 1 := by
  have h0 : step^[0] 184 = 184 := rfl
  have h1 : step^[1] 184 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 8) (q := 23) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 23)))) (by norm_num : 184 + 184 / 23 + 1 = 193))
  have h2 : step^[2] 184 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 184 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_186 : ∃ i j : ℕ, (step^[i]) 186 = (step^[j]) 1 := by
  have h0 : step^[0] 186 = 186 := rfl
  have h1 : step^[1] 186 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 6) (q := 31) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 31)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 31))) (by norm_num : 186 + 186 / 31 + 1 = 193))
  have h2 : step^[2] 186 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 186 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_188 : ∃ i j : ℕ, (step^[i]) 188 = (step^[j]) 1 := by
  have h0 : step^[0] 188 = 188 := rfl
  have h1 : step^[1] 188 = 193 := iter_succ_eq h0 (step_eq_of_mul (m := 4) (q := 47) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 47)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 47))) (by norm_num : 188 + 188 / 47 + 1 = 193))
  have h2 : step^[2] 188 = 195 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 193) (by norm_num : 193 + 193 / 193 + 1 = 195))
  have h3 : step^[3] 188 = 211 := iter_succ_eq h2 (step_eq_of_mul (m := 15) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 195 + 195 / 13 + 1 = 211))
  exact ⟨3, 40, Eq.trans h3 traj1_40.symm⟩
private theorem merge_190 : ∃ i j : ℕ, (step^[i]) 190 = (step^[j]) 1 := by
  have h0 : step^[0] 190 = 190 := rfl
  have h1 : step^[1] 190 = 201 := iter_succ_eq h0 (step_eq_of_mul (m := 10) (q := 19) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 19)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 19))) (by norm_num : 190 + 190 / 19 + 1 = 201))
  exact ⟨1, 38, Eq.trans h1 traj1_38.symm⟩
private theorem merge_192 : ∃ i j : ℕ, (step^[i]) 192 = (step^[j]) 1 := by
  have h0 : step^[0] 192 = 192 := rfl
  have h1 : step^[1] 192 = 257 := iter_succ_eq h0 (step_eq_of_mul (m := 64) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 32 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 16 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 8 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 4 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 2 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 3))))))) (by norm_num : 192 + 192 / 3 + 1 = 257))
  have h2 : step^[2] 192 = 259 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 257) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 257) (by norm_num : 257 + 257 / 257 + 1 = 259))
  have h3 : step^[3] 192 = 267 := iter_succ_eq h2 (step_eq_of_mul (m := 7) (q := 37) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 37)) (by norm_num : 259 + 259 / 37 + 1 = 267))
  have h4 : step^[4] 192 = 271 := iter_succ_eq h3 (step_eq_of_mul (m := 3) (q := 89) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 89)) (by norm_num : 267 + 267 / 89 + 1 = 271))
  exact ⟨4, 44, Eq.trans h4 traj1_44.symm⟩
private theorem merge_194 : ∃ i j : ℕ, (step^[i]) 194 = (step^[j]) 1 := by
  have h0 : step^[0] 194 = 194 := rfl
  have h1 : step^[1] 194 = 197 := iter_succ_eq h0 (step_eq_of_mul (m := 2) (q := 97) (by norm_num) (by norm_num) (by norm_num) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 97)) (by norm_num : 194 + 194 / 97 + 1 = 197))
  have h2 : step^[2] 194 = 199 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 197) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 197) (by norm_num : 197 + 197 / 197 + 1 = 199))
  exact ⟨2, 37, Eq.trans h2 traj1_37.symm⟩
private theorem merge_196 : ∃ i j : ℕ, (step^[i]) 196 = (step^[j]) 1 := by
  have h0 : step^[0] 196 = 196 := rfl
  have h1 : step^[1] 196 = 225 := iter_succ_eq h0 (step_eq_of_mul (m := 28) (q := 7) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 14 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 7 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 7)) (gpf_prime_le (by norm_num : Nat.Prime 7) (by norm_num : 7 ≤ 7)))) (by norm_num : 196 + 196 / 7 + 1 = 225))
  exact ⟨1, 43, Eq.trans h1 traj1_43.symm⟩
private theorem merge_198 : ∃ i j : ℕ, (step^[i]) 198 = (step^[j]) 1 := by
  have h0 : step^[0] 198 = 198 := rfl
  have h1 : step^[1] 198 = 217 := iter_succ_eq h0 (step_eq_of_mul (m := 18) (q := 11) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 11)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 11)))) (by norm_num : 198 + 198 / 11 + 1 = 217))
  exact ⟨1, 42, Eq.trans h1 traj1_42.symm⟩
private theorem merge_200 : ∃ i j : ℕ, (step^[i]) 200 = (step^[j]) 1 := by
  have h0 : step^[0] 200 = 200 := rfl
  have h1 : step^[1] 200 = 241 := iter_succ_eq h0 (step_eq_of_mul (m := 40) (q := 5) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 20 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 10 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_mul_le (by norm_num : 2 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 2) (by norm_num : 2 ≤ 5)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 5))))) (by norm_num : 200 + 200 / 5 + 1 = 241))
  have h2 : step^[2] 200 = 243 := iter_succ_eq h1 (step_eq_of_mul (m := 1) (q := 241) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 241) (by norm_num : 241 + 241 / 241 + 1 = 243))
  have h3 : step^[3] 200 = 325 := iter_succ_eq h2 (step_eq_of_mul (m := 81) (q := 3) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 27 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 3))))) (by norm_num : 243 + 243 / 3 + 1 = 325))
  have h4 : step^[4] 200 = 351 := iter_succ_eq h3 (step_eq_of_mul (m := 25) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 5 ≠ 0) (by norm_num : 5 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 5) (by norm_num : 5 ≤ 13))) (by norm_num : 325 + 325 / 13 + 1 = 351))
  have h5 : step^[5] 200 = 379 := iter_succ_eq h4 (step_eq_of_mul (m := 27) (q := 13) (by norm_num) (by norm_num) (by norm_num) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 9 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_mul_le (by norm_num : 3 ≠ 0) (by norm_num : 3 ≠ 0) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)) (gpf_prime_le (by norm_num : Nat.Prime 3) (by norm_num : 3 ≤ 13)))) (by norm_num : 351 + 351 / 13 + 1 = 379))
  have h6 : step^[6] 200 = 381 := iter_succ_eq h5 (step_eq_of_mul (m := 1) (q := 379) (by norm_num) (by norm_num) (by norm_num) (by simp : (1 : ℕ).primeFactors.sup id ≤ 379) (by norm_num : 379 + 379 / 379 + 1 = 381))
  exact ⟨6, 52, Eq.trans h6 traj1_52.symm⟩
private theorem block_1_25 (q : ℕ) (hlo : 1 ≤ q) (hhi : q ≤ 25) :
    ∃ i j : ℕ, (step^[i]) (2 * q) = (step^[j]) 1 := by
  interval_cases q
  · exact merge_2
  · exact merge_4
  · exact merge_6
  · exact merge_8
  · exact merge_10
  · exact merge_12
  · exact merge_14
  · exact merge_16
  · exact merge_18
  · exact merge_20
  · exact merge_22
  · exact merge_24
  · exact merge_26
  · exact merge_28
  · exact merge_30
  · exact merge_32
  · exact merge_34
  · exact merge_36
  · exact merge_38
  · exact merge_40
  · exact merge_42
  · exact merge_44
  · exact merge_46
  · exact merge_48
  · exact merge_50
private theorem block_26_50 (q : ℕ) (hlo : 26 ≤ q) (hhi : q ≤ 50) :
    ∃ i j : ℕ, (step^[i]) (2 * q) = (step^[j]) 1 := by
  interval_cases q
  · exact merge_52
  · exact merge_54
  · exact merge_56
  · exact merge_58
  · exact merge_60
  · exact merge_62
  · exact merge_64
  · exact merge_66
  · exact merge_68
  · exact merge_70
  · exact merge_72
  · exact merge_74
  · exact merge_76
  · exact merge_78
  · exact merge_80
  · exact merge_82
  · exact merge_84
  · exact merge_86
  · exact merge_88
  · exact merge_90
  · exact merge_92
  · exact merge_94
  · exact merge_96
  · exact merge_98
  · exact merge_100
private theorem block_51_75 (q : ℕ) (hlo : 51 ≤ q) (hhi : q ≤ 75) :
    ∃ i j : ℕ, (step^[i]) (2 * q) = (step^[j]) 1 := by
  interval_cases q
  · exact merge_102
  · exact merge_104
  · exact merge_106
  · exact merge_108
  · exact merge_110
  · exact merge_112
  · exact merge_114
  · exact merge_116
  · exact merge_118
  · exact merge_120
  · exact merge_122
  · exact merge_124
  · exact merge_126
  · exact merge_128
  · exact merge_130
  · exact merge_132
  · exact merge_134
  · exact merge_136
  · exact merge_138
  · exact merge_140
  · exact merge_142
  · exact merge_144
  · exact merge_146
  · exact merge_148
  · exact merge_150
private theorem block_76_100 (q : ℕ) (hlo : 76 ≤ q) (hhi : q ≤ 100) :
    ∃ i j : ℕ, (step^[i]) (2 * q) = (step^[j]) 1 := by
  interval_cases q
  · exact merge_152
  · exact merge_154
  · exact merge_156
  · exact merge_158
  · exact merge_160
  · exact merge_162
  · exact merge_164
  · exact merge_166
  · exact merge_168
  · exact merge_170
  · exact merge_172
  · exact merge_174
  · exact merge_176
  · exact merge_178
  · exact merge_180
  · exact merge_182
  · exact merge_184
  · exact merge_186
  · exact merge_188
  · exact merge_190
  · exact merge_192
  · exact merge_194
  · exact merge_196
  · exact merge_198
  · exact merge_200
private theorem merge_of_le (n : ℕ) (hpos : 1 ≤ n) (hle : n ≤ 200) (heven : n % 2 = 0) :
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  have hnq : n = 2 * (n / 2) := by omega
  rw [hnq]; set q := n / 2
  have hqlo : 1 ≤ q := by omega
  have hqhi : q ≤ 100 := by omega
  rcases Nat.lt_or_ge q 26 with h | h
  · exact block_1_25 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 51 with h | h
  · exact block_26_50 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 76 with h | h
  · exact block_51_75 q (by omega) (Nat.lt_succ_iff.mp h)
  exact block_76_100 q (by omega) hqhi

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → (∀ m : ℕ, 1 ≤ m → step m ≠ n) → n % 2 = 0 → ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1
def H2 : Prop := ∀ n : ℕ, 200 < n → (∀ m : ℕ, 1 ≤ m → step m ≠ n) → n % 2 = 0 → ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1

theorem H1_holds : H1 := fun n hpos hle _ heven => merge_of_le n hpos hle heven

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4.H1 := by
  intro h1 h2 n hpos hsrc heven
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h hsrc heven
  · exact h1 n hpos h hsrc heven

end OMA.R_oeis_a269304_R4_H1_R1
