import OMAReductions.R_oeis_a353313_R1_H1_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 937 with n ≡ 19 (mod 27) of H2 of oeis-a353313.R1.H1.R1.
  The leftover is the same statement for n > 937.
-/

namespace OMA.R_oeis_a353313_R1_H1_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 19) ∧ step^[p] (step^[t] (27 * 0 + 19)) = step^[t] (27 * 0 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[11] 19 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 19) ∧ step^[p] (step^[t] (27 * 1 + 19)) = step^[t] (27 * 1 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[4] 46 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 19) ∧ step^[p] (step^[t] (27 * 2 + 19)) = step^[t] (27 * 2 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 73 = 270) (by decide : step^[15] 270 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 19) ∧ step^[p] (step^[t] (27 * 3 + 19)) = step^[t] (27 * 3 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 100 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 19) ∧ step^[p] (step^[t] (27 * 4 + 19)) = step^[t] (27 * 4 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 127 = 11210) (by decide : step^[15] 11210 = 7644)) (by decide : step^[15] 7644 = 1043)) (by decide : step^[7] 1043 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 19) ∧ step^[p] (step^[t] (27 * 5 + 19)) = step^[t] (27 * 5 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 154 = 110) (by decide : step^[15] 110 = 100)) (by decide : step^[8] 100 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 19) ∧ step^[p] (step^[t] (27 * 6 + 19)) = step^[t] (27 * 6 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 181 = 3159) (by decide : step^[8] 3159 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 19) ∧ step^[p] (step^[t] (27 * 7 + 19)) = step^[t] (27 * 7 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 208 = 150) (by decide : step^[3] 150 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 19) ∧ step^[p] (step^[t] (27 * 8 + 19)) = step^[t] (27 * 8 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 235 = 4085) (by decide : step^[11] 4085 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 19) ∧ step^[p] (step^[t] (27 * 9 + 19)) = step^[t] (27 * 9 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 262 = 909) (by decide : step^[12] 909 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 19) ∧ step^[p] (step^[t] (27 * 10 + 19)) = step^[t] (27 * 10 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 289 = 144) (by decide : step^[6] 144 = 144)
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 19) ∧ step^[p] (step^[t] (27 * 11 + 19)) = step^[t] (27 * 11 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 316 = 27235) (by decide : step^[15] 27235 = 11586325)) (by decide : step^[15] 11586325 = 197136769)) (by decide : step^[15] 197136769 = 134168019)) (by decide : step^[15] 134168019 = 730504)) (by decide : step^[15] 730504 = 2485873)) (by decide : step^[15] 2485873 = 42296185)) (by decide : step^[15] 42296185 = 3598259544)) (by decide : step^[15] 3598259544 = 19591335)) (by decide : step^[15] 19591335 = 533345)) (by decide : step^[15] 533345 = 1814940)) (by decide : step^[15] 1814940 = 399)) (by decide : step^[15] 399 = 1450)) (by decide : step^[15] 1450 = 4949)) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 19) ∧ step^[p] (step^[t] (27 * 12 + 19)) = step^[t] (27 * 12 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 343 = 1180) (by decide : step^[15] 1180 = 4059)) (by decide : step^[15] 4059 = 2799)) (by decide : step^[15] 2799 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 19) ∧ step^[p] (step^[t] (27 * 13 + 19)) = step^[t] (27 * 13 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 370 = 260) (by decide : step^[15] 260 = 200)) (by decide : step^[15] 200 = 17303)) (by decide : step^[15] 17303 = 11809)) (by decide : step^[15] 11809 = 323)) (by decide : step^[3] 323 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 19) ∧ step^[p] (step^[t] (27 * 14 + 19)) = step^[t] (27 * 14 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 397 = 34048) (by decide : step^[15] 34048 = 579450)) (by decide : step^[15] 579450 = 394384)) (by decide : step^[15] 394384 = 268460)) (by decide : step^[15] 268460 = 1475)) (by decide : step^[15] 1475 = 126100)) (by decide : step^[15] 126100 = 2145616)) (by decide : step^[15] 2145616 = 182534049)) (by decide : step^[15] 182534049 = 24845930)) (by decide : step^[15] 24845930 = 3381975)) (by decide : step^[15] 3381975 = 11508684)) (by decide : step^[15] 11508684 = 195815684)) (by decide : step^[15] 195815684 = 133268872)) (by decide : step^[15] 133268872 = 725605)) (by decide : step^[15] 725605 = 2469200)) (by decide : step^[15] 2469200 = 67220)) (by decide : step^[15] 67220 = 375)) (by decide : step^[15] 375 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 19) ∧ step^[p] (step^[t] (27 * 15 + 19)) = step^[t] (27 * 15 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 424 = 298) (by decide : step^[15] 298 = 43)) (by decide : step^[15] 43 = 4034)) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 19) ∧ step^[p] (step^[t] (27 * 16 + 19)) = step^[t] (27 * 16 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 451 = 311) (by decide : step^[15] 311 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 19) ∧ step^[p] (step^[t] (27 * 17 + 19)) = step^[t] (27 * 17 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 478 = 8194) (by decide : step^[15] 8194 = 27935)) (by decide : step^[15] 27935 = 19025)) (by decide : step^[15] 19025 = 323915)) (by decide : step^[15] 323915 = 1102284)) (by decide : step^[15] 1102284 = 30034)) (by decide : step^[15] 30034 = 511210)) (by decide : step^[15] 511210 = 8698090)) (by decide : step^[15] 8698090 = 5919780)) (by decide : step^[15] 5919780 = 805785)) (by decide : step^[15] 805785 = 109710)) (by decide : step^[15] 109710 = 603)) (by decide : step^[15] 603 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 19) ∧ step^[p] (step^[t] (27 * 18 + 19)) = step^[t] (27 * 18 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[10] 505 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 19) ∧ step^[p] (step^[t] (27 * 19 + 19)) = step^[t] (27 * 19 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 532 = 370) (by decide : step^[15] 370 = 260)) (by decide : step^[15] 260 = 200)) (by decide : step^[15] 200 = 17303)) (by decide : step^[15] 17303 = 11809)) (by decide : step^[15] 11809 = 323)) (by decide : step^[3] 323 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 19) ∧ step^[p] (step^[t] (27 * 20 + 19)) = step^[t] (27 * 20 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 559 = 385) (by decide : step^[15] 385 = 58)) (by decide : step^[6] 58 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 19) ∧ step^[p] (step^[t] (27 * 21 + 19)) = step^[t] (27 * 21 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 586 = 404) (by decide : step^[3] 404 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 19) ∧ step^[p] (step^[t] (27 * 22 + 19)) = step^[t] (27 * 22 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 613 = 10519) (by decide : step^[6] 10519 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 19) ∧ step^[p] (step^[t] (27 * 23 + 19)) = step^[t] (27 * 23 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 640 = 10950) (by decide : step^[15] 10950 = 186478)) (by decide : step^[15] 186478 = 3172898)) (by decide : step^[15] 3172898 = 3458)) (by decide : step^[15] 3458 = 473)) (by decide : step^[15] 473 = 13)) (by decide : step^[3] 13 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 19) ∧ step^[p] (step^[t] (27 * 24 + 19)) = step^[t] (27 * 24 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 667 = 94) (by decide : step^[15] 94 = 2210)) (by decide : step^[2] 2210 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 19) ∧ step^[p] (step^[t] (27 * 25 + 19)) = step^[t] (27 * 25 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 694 = 103) (by decide : step^[8] 103 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 19) ∧ step^[p] (step^[t] (27 * 26 + 19)) = step^[t] (27 * 26 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 721 = 308159) (by decide : step^[15] 308159 = 41960)) (by decide : step^[15] 41960 = 28600)) (by decide : step^[15] 28600 = 2433353)) (by decide : step^[15] 2433353 = 66245)) (by decide : step^[15] 66245 = 5635900)) (by decide : step^[15] 5635900 = 153430)) (by decide : step^[15] 153430 = 522159)) (by decide : step^[15] 522159 = 1776910)) (by decide : step^[15] 1776910 = 241875)) (by decide : step^[15] 241875 = 164665)) (by decide : step^[15] 164665 = 2801765)) (by decide : step^[15] 2801765 = 9534200)) (by decide : step^[15] 9534200 = 162220560)) (by decide : step^[15] 162220560 = 22080945)) (by decide : step^[15] 22080945 = 375698169)) (by decide : step^[15] 375698169 = 16365)) (by decide : step^[15] 16365 = 94)) (by decide : step^[15] 94 = 2210)) (by decide : step^[2] 2210 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 19) ∧ step^[p] (step^[t] (27 * 27 + 19)) = step^[t] (27 * 27 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 748 = 12790) (by decide : step^[15] 12790 = 217678)) (by decide : step^[15] 217678 = 5960)) (by decide : step^[15] 5960 = 835)) (by decide : step^[15] 835 = 116)) (by decide : step^[15] 116 = 19)) (by decide : step^[11] 19 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 19) ∧ step^[p] (step^[t] (27 * 28 + 19)) = step^[t] (27 * 28 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 775 = 110) (by decide : step^[15] 110 = 100)) (by decide : step^[8] 100 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 19) ∧ step^[p] (step^[t] (27 * 29 + 19)) = step^[t] (27 * 29 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 802 = 111) (by decide : step^[14] 111 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 19) ∧ step^[p] (step^[t] (27 * 30 + 19)) = step^[t] (27 * 30 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 829 = 14169) (by decide : step^[15] 14169 = 9685)) (by decide : step^[15] 9685 = 6599)) (by decide : step^[15] 6599 = 112335)) (by decide : step^[15] 112335 = 382320)) (by decide : step^[15] 382320 = 5)) (by decide : step^[13] 5 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 19) ∧ step^[p] (step^[t] (27 * 31 + 19)) = step^[t] (27 * 31 + 19) :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 856 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 19) ∧ step^[p] (step^[t] (27 * 32 + 19)) = step^[t] (27 * 32 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 883 = 3060) (by decide : step^[15] 3060 = 10519)) (by decide : step^[6] 10519 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_33 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 33 + 19) ∧ step^[p] (step^[t] (27 * 33 + 19)) = step^[t] (27 * 33 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 910 = 129) (by decide : step^[15] 129 = 2419)) (by decide : step^[15] 2419 = 8250)) (by decide : step^[15] 8250 = 5628)) (by decide : step^[10] 5628 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_34 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 34 + 19) ∧ step^[p] (step^[t] (27 * 34 + 19)) = step^[t] (27 * 34 + 19) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 937 = 16023) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 19) ∧ step^[p] (step^[t] (27 * q + 19)) = step^[t] (27 * q + 19) := by
  interval_cases q
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
private theorem exists_block_20_34 (q : ℕ) (hlo : 20 ≤ q) (hhi : q ≤ 34) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 19) ∧ step^[p] (step^[t] (27 * q + 19)) = step^[t] (27 * q + 19) := by
  interval_cases q
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 34) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 19) ∧ step^[p] (step^[t] (27 * q + 19)) = step^[t] (27 * q + 19) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  exact exists_block_20_34 q h20 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 937 → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 937 < n → n % 27 = 19 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 19 := by omega
  have hqle : n / 27 ≤ 34 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1.H2 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 937 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H1_R1_H2_R1
