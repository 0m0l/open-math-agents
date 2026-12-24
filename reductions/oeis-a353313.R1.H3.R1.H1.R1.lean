import OMAReductions.R_oeis_a353313_R1_H3_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 869 with n ≡ 5 (mod 27) of H1 of oeis-a353313.R1.H3.R1.
  The leftover is the same statement for n > 869.
-/

namespace OMA.R_oeis_a353313_R1_H3_R1_H1_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 5) ∧ step^[p] (step^[t] (27 * 0 + 5)) = step^[t] (27 * 0 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 5 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 5) ∧ step^[p] (step^[t] (27 * 1 + 5)) = step^[t] (27 * 1 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 32 = 794) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 5) ∧ step^[p] (step^[t] (27 * 2 + 5)) = step^[t] (27 * 2 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 59 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 5) ∧ step^[p] (step^[t] (27 * 3 + 5)) = step^[t] (27 * 3 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 86 = 335) (by decide : step^[15] 335 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 5) ∧ step^[p] (step^[t] (27 * 4 + 5)) = step^[t] (27 * 4 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 113 = 400) (by decide : step^[15] 400 = 290)) (by decide : step^[15] 290 = 1325)) (by decide : step^[3] 1325 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 5) ∧ step^[p] (step^[t] (27 * 5 + 5)) = step^[t] (27 * 5 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 140 = 2450) (by decide : step^[12] 2450 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 5) ∧ step^[p] (step^[t] (27 * 6 + 5)) = step^[t] (27 * 6 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 167 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 5) ∧ step^[p] (step^[t] (27 * 7 + 5)) = step^[t] (27 * 7 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[15] 194 = 144) (by decide : step^[6] 144 = 144)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 5) ∧ step^[p] (step^[t] (27 * 8 + 5)) = step^[t] (27 * 8 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 221 = 155) (by decide : step^[15] 155 = 119)) (by decide : step^[15] 119 = 51909)) (by decide : step^[15] 51909 = 7084)) (by decide : step^[15] 7084 = 969)) (by decide : step^[4] 969 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 5) ∧ step^[p] (step^[t] (27 * 9 + 5)) = step^[t] (27 * 9 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 248 = 184) (by decide : step^[10] 184 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 5) ∧ step^[p] (step^[t] (27 * 10 + 5)) = step^[t] (27 * 10 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 275 = 960) (by decide : step^[15] 960 = 684)) (by decide : step^[15] 684 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 5) ∧ step^[p] (step^[t] (27 * 11 + 5)) = step^[t] (27 * 11 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[11] 302 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 5) ∧ step^[p] (step^[t] (27 * 12 + 5)) = step^[t] (27 * 12 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 329 = 1144) (by decide : step^[15] 1144 = 97685)) (by decide : step^[15] 97685 = 544)) (by decide : step^[13] 544 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 5) ∧ step^[p] (step^[t] (27 * 13 + 5)) = step^[t] (27 * 13 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 356 = 248) (by decide : step^[15] 248 = 184)) (by decide : step^[10] 184 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 5) ∧ step^[p] (step^[t] (27 * 14 + 5)) = step^[t] (27 * 14 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 383 = 6569) (by decide : step^[15] 6569 = 559434)) (by decide : step^[15] 559434 = 9518694)) (by decide : step^[15] 9518694 = 10374)) (by decide : step^[15] 10374 = 1419)) (by decide : step^[15] 1419 = 39)) (by decide : step^[4] 39 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 5) ∧ step^[p] (step^[t] (27 * 15 + 5)) = step^[t] (27 * 15 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 410 = 35165) (by decide : step^[15] 35165 = 975)) (by decide : step^[15] 975 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 5) ∧ step^[p] (step^[t] (27 * 16 + 5)) = step^[t] (27 * 16 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 437 = 305) (by decide : step^[11] 305 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 5) ∧ step^[p] (step^[t] (27 * 17 + 5)) = step^[t] (27 * 17 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 464 = 65) (by decide : step^[15] 65 = 59)) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 5) ∧ step^[p] (step^[t] (27 * 18 + 5)) = step^[t] (27 * 18 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 491 = 210169) (by decide : step^[15] 210169 = 3576029)) (by decide : step^[15] 3576029 = 60844683)) (by decide : step^[15] 60844683 = 41409885)) (by decide : step^[15] 41409885 = 1127325)) (by decide : step^[15] 1127325 = 3836228)) (by decide : step^[15] 3836228 = 326359475)) (by decide : step^[15] 326359475 = 222114789)) (by decide : step^[15] 222114789 = 1209344)) (by decide : step^[15] 1209344 = 4115335)) (by decide : step^[15] 4115335 = 112035)) (by decide : step^[15] 112035 = 125)) (by decide : step^[15] 125 = 11210)) (by decide : step^[15] 11210 = 7644)) (by decide : step^[15] 7644 = 1043)) (by decide : step^[7] 1043 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 5) ∧ step^[p] (step^[t] (27 * 19 + 5)) = step^[t] (27 * 19 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 518 = 1785) (by decide : step^[15] 1785 = 248)) (by decide : step^[15] 248 = 184)) (by decide : step^[10] 184 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 5) ∧ step^[p] (step^[t] (27 * 20 + 5)) = step^[t] (27 * 20 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 545 = 76) (by decide : step^[15] 76 = 1450)) (by decide : step^[15] 1450 = 4949)) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 5) ∧ step^[p] (step^[t] (27 * 21 + 5)) = step^[t] (27 * 21 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 572 = 1965) (by decide : step^[15] 1965 = 1353)) (by decide : step^[15] 1353 = 933)) (by decide : step^[15] 933 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 5) ∧ step^[p] (step^[t] (27 * 22 + 5)) = step^[t] (27 * 22 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 599 = 256725) (by decide : step^[15] 256725 = 174935)) (by decide : step^[9] 174935 = 17358894)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17358894 = 3785) (by decide : step^[15] 3785 = 64451)) (by decide : step^[15] 64451 = 43875)) (by decide : step^[15] 43875 = 240)) (by decide : step^[15] 240 = 1325)) (by decide : step^[15] 1325 = 22669)) (by decide : step^[13] 22669 = 17358894))
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 5) ∧ step^[p] (step^[t] (27 * 23 + 5)) = step^[t] (27 * 23 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 626 = 430) (by decide : step^[15] 430 = 310)) (by decide : step^[15] 310 = 284)) (by decide : step^[6] 284 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 5) ∧ step^[p] (step^[t] (27 * 24 + 5)) = step^[t] (27 * 24 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 653 = 55820) (by decide : step^[15] 55820 = 7599)) (by decide : step^[11] 7599 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 5) ∧ step^[p] (step^[t] (27 * 25 + 5)) = step^[t] (27 * 25 + 5) :=
  mk_cycle (by omega) (by decide) (by decide : step^[11] 680 = 15) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 5) ∧ step^[p] (step^[t] (27 * 26 + 5)) = step^[t] (27 * 26 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 707 = 2434) (by decide : step^[15] 2434 = 1678)) (by decide : step^[15] 1678 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 5) ∧ step^[p] (step^[t] (27 * 27 + 5)) = step^[t] (27 * 27 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 734 = 101) (by decide : step^[10] 101 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 5) ∧ step^[p] (step^[t] (27 * 28 + 5)) = step^[t] (27 * 28 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 761 = 523) (by decide : step^[15] 523 = 1810)) (by decide : step^[15] 1810 = 31144)) (by decide : step^[15] 31144 = 4249)) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 5) ∧ step^[p] (step^[t] (27 * 29 + 5)) = step^[t] (27 * 29 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 788 = 67325) (by decide : step^[15] 67325 = 1835)) (by decide : step^[15] 1835 = 6310)) (by decide : step^[7] 6310 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 5) ∧ step^[p] (step^[t] (27 * 30 + 5)) = step^[t] (27 * 30 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 815 = 585) (by decide : step^[15] 585 = 19)) (by decide : step^[11] 19 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 5) ∧ step^[p] (step^[t] (27 * 31 + 5)) = step^[t] (27 * 31 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 842 = 578) (by decide : step^[15] 578 = 5)) (by decide : step^[13] 5 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 5) ∧ step^[p] (step^[t] (27 * 32 + 5)) = step^[t] (27 * 32 + 5) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 869 = 2968) (by decide : step^[15] 2968 = 10129)) (by decide : step^[12] 10129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 5) ∧ step^[p] (step^[t] (27 * q + 5)) = step^[t] (27 * q + 5) := by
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
private theorem exists_block_20_32 (q : ℕ) (hlo : 20 ≤ q) (hhi : q ≤ 32) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 5) ∧ step^[p] (step^[t] (27 * q + 5)) = step^[t] (27 * q + 5) := by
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

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 32) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 5) ∧ step^[p] (step^[t] (27 * q + 5)) = step^[t] (27 * q + 5) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  exact exists_block_20_32 q h20 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 869 → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 869 < n → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 5 := by omega
  have hqle : n / 27 ≤ 32 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1.H1 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 869 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H3_R1_H1_R1
