import OMAReductions.R_oeis_a353313_R1_H4_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 1600 with n ≡ 7 (mod 27) of H1 of oeis-a353313.R1.H4.R1.
  The leftover is the same statement for n > 1600.
-/

namespace OMA.R_oeis_a353313_R1_H4_R1_H1_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 7) ∧ step^[p] (step^[t] (27 * 0 + 7)) = step^[t] (27 * 0 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[4] 7 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 7) ∧ step^[p] (step^[t] (27 * 1 + 7)) = step^[t] (27 * 1 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[10] 34 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 7) ∧ step^[p] (step^[t] (27 * 2 + 7)) = step^[t] (27 * 2 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 61 = 59) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 7) ∧ step^[p] (step^[t] (27 * 3 + 7)) = step^[t] (27 * 3 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 88 = 311) (by decide : step^[15] 311 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 7) ∧ step^[p] (step^[t] (27 * 4 + 7)) = step^[t] (27 * 4 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 115 = 85) (by decide : step^[1] 85 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 7) ∧ step^[p] (step^[t] (27 * 5 + 7)) = step^[t] (27 * 5 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 142 = 519) (by decide : step^[15] 519 = 475)) (by decide : step^[5] 475 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 7) ∧ step^[p] (step^[t] (27 * 6 + 7)) = step^[t] (27 * 6 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 169 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 7) ∧ step^[p] (step^[t] (27 * 7 + 7)) = step^[t] (27 * 7 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 196 = 685) (by decide : step^[15] 685 = 58610)) (by decide : step^[15] 58610 = 325)) (by decide : step^[14] 325 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 7) ∧ step^[p] (step^[t] (27 * 8 + 7)) = step^[t] (27 * 8 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 223 = 810) (by decide : step^[15] 810 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 7) ∧ step^[p] (step^[t] (27 * 9 + 7)) = step^[t] (27 * 9 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 250 = 869) (by decide : step^[15] 869 = 2968)) (by decide : step^[15] 2968 = 10129)) (by decide : step^[12] 10129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 7) ∧ step^[p] (step^[t] (27 * 10 + 7)) = step^[t] (27 * 10 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 277 = 195) (by decide : step^[15] 195 = 34)) (by decide : step^[10] 34 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 7) ∧ step^[p] (step^[t] (27 * 11 + 7)) = step^[t] (27 * 11 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 304 = 1053) (by decide : step^[7] 1053 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 7) ∧ step^[p] (step^[t] (27 * 12 + 7)) = step^[t] (27 * 12 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 331 = 5725) (by decide : step^[15] 5725 = 19504)) (by decide : step^[15] 19504 = 13284)) (by decide : step^[15] 13284 = 370)) (by decide : step^[15] 370 = 260)) (by decide : step^[15] 260 = 200)) (by decide : step^[15] 200 = 17303)) (by decide : step^[15] 17303 = 11809)) (by decide : step^[15] 11809 = 323)) (by decide : step^[3] 323 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 7) ∧ step^[p] (step^[t] (27 * 13 + 7)) = step^[t] (27 * 13 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 358 = 154034) (by decide : step^[15] 154034 = 104960)) (by decide : step^[10] 104960 = 17358894)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17358894 = 3785) (by decide : step^[15] 3785 = 64451)) (by decide : step^[15] 64451 = 43875)) (by decide : step^[15] 43875 = 240)) (by decide : step^[15] 240 = 1325)) (by decide : step^[15] 1325 = 22669)) (by decide : step^[13] 22669 = 17358894))
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 7) ∧ step^[p] (step^[t] (27 * 14 + 7)) = step^[t] (27 * 14 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 385 = 58) (by decide : step^[6] 58 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 7) ∧ step^[p] (step^[t] (27 * 15 + 7)) = step^[t] (27 * 15 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 412 = 882809) (by decide : step^[15] 882809 = 24035)) (by decide : step^[15] 24035 = 16369)) (by decide : step^[15] 16369 = 1392850)) (by decide : step^[15] 1392850 = 947960)) (by decide : step^[15] 947960 = 3225869)) (by decide : step^[15] 3225869 = 10977400)) (by decide : step^[15] 10977400 = 7471040)) (by decide : step^[15] 7471040 = 1016935)) (by decide : step^[15] 1016935 = 5540)) (by decide : step^[15] 5540 = 94400)) (by decide : step^[15] 94400 = 321275)) (by decide : step^[15] 321275 = 8747)) (by decide : step^[6] 8747 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 7) ∧ step^[p] (step^[t] (27 * 16 + 7)) = step^[t] (27 * 16 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 439 = 303) (by decide : step^[11] 303 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 7) ∧ step^[p] (step^[t] (27 * 17 + 7)) = step^[t] (27 * 17 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 466 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 7) ∧ step^[p] (step^[t] (27 * 18 + 7)) = step^[t] (27 * 18 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 493 = 70) (by decide : step^[15] 70 = 31144)) (by decide : step^[15] 31144 = 4249)) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 7) ∧ step^[p] (step^[t] (27 * 19 + 7)) = step^[t] (27 * 19 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 520 = 8904) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 7) ∧ step^[p] (step^[t] (27 * 20 + 7)) = step^[t] (27 * 20 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 547 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 7) ∧ step^[p] (step^[t] (27 * 21 + 7)) = step^[t] (27 * 21 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 574 = 1969) (by decide : step^[15] 1969 = 1353)) (by decide : step^[15] 1353 = 933)) (by decide : step^[15] 933 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 7) ∧ step^[p] (step^[t] (27 * 22 + 7)) = step^[t] (27 * 22 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 601 = 415) (by decide : step^[15] 415 = 309)) (by decide : step^[9] 309 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 7) ∧ step^[p] (step^[t] (27 * 23 + 7)) = step^[t] (27 * 23 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 628 = 450) (by decide : step^[4] 450 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 7) ∧ step^[p] (step^[t] (27 * 24 + 7)) = step^[t] (27 * 24 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 655 = 451) (by decide : step^[15] 451 = 311)) (by decide : step^[15] 311 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 7) ∧ step^[p] (step^[t] (27 * 25 + 7)) = step^[t] (27 * 25 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 682 = 2333) (by decide : step^[15] 2333 = 39749)) (by decide : step^[15] 39749 = 16909085)) (by decide : step^[15] 16909085 = 57540244)) (by decide : step^[15] 57540244 = 1566440)) (by decide : step^[15] 1566440 = 42650)) (by decide : step^[15] 42650 = 1164)) (by decide : step^[15] 1164 = 173)) (by decide : step^[15] 173 = 794)) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 7) ∧ step^[p] (step^[t] (27 * 26 + 7)) = step^[t] (27 * 26 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 709 = 499) (by decide : step^[15] 499 = 74)) (by decide : step^[15] 74 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 7) ∧ step^[p] (step^[t] (27 * 27 + 7)) = step^[t] (27 * 27 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 736 = 12594) (by decide : step^[15] 12594 = 42925)) (by decide : step^[15] 42925 = 3652360)) (by decide : step^[15] 3652360 = 62143460)) (by decide : step^[15] 62143460 = 8458775)) (by decide : step^[15] 8458775 = 46060)) (by decide : step^[15] 46060 = 6273)) (by decide : step^[15] 6273 = 185)) (by decide : step^[15] 185 = 169)) (by decide : step^[7] 169 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 7) ∧ step^[p] (step^[t] (27 * 28 + 7)) = step^[t] (27 * 28 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 763 = 2610) (by decide : step^[15] 2610 = 475)) (by decide : step^[5] 475 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 7) ∧ step^[p] (step^[t] (27 * 29 + 7)) = step^[t] (27 * 29 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 790 = 24) (by decide : step^[2] 24 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 7) ∧ step^[p] (step^[t] (27 * 30 + 7)) = step^[t] (27 * 30 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 817 = 2794) (by decide : step^[15] 2794 = 1934)) (by decide : step^[15] 1934 = 58)) (by decide : step^[6] 58 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 7) ∧ step^[p] (step^[t] (27 * 31 + 7)) = step^[t] (27 * 31 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 844 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 7) ∧ step^[p] (step^[t] (27 * 32 + 7)) = step^[t] (27 * 32 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 871 = 120) (by decide : step^[2] 120 = 69)) (by decide : step^[3] 69 = 69)
private theorem exists_33 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 33 + 7) ∧ step^[p] (step^[t] (27 * 33 + 7)) = step^[t] (27 * 33 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 898 = 76669) (by decide : step^[15] 76669 = 1304685)) (by decide : step^[15] 1304685 = 887975)) (by decide : step^[15] 887975 = 3021810)) (by decide : step^[15] 3021810 = 82266)) (by decide : step^[15] 82266 = 1400100)) (by decide : step^[15] 1400100 = 119111325)) (by decide : step^[15] 119111325 = 2026629409)) (by decide : step^[15] 2026629409 = 11034320)) (by decide : step^[15] 11034320 = 7509780)) (by decide : step^[15] 7509780 = 25555725)) (by decide : step^[15] 25555725 = 17392815)) (by decide : step^[15] 17392815 = 2367458)) (by decide : step^[15] 2367458 = 2580)) (by decide : step^[15] 2580 = 1794)) (by decide : step^[15] 1794 = 11)) (by decide : step^[3] 11 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_34 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 34 + 7) ∧ step^[p] (step^[t] (27 * 34 + 7)) = step^[t] (27 * 34 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 925 = 15909) (by decide : step^[15] 15909 = 54184)) (by decide : step^[15] 54184 = 1476)) (by decide : step^[15] 1476 = 1034)) (by decide : step^[15] 1034 = 145)) (by decide : step^[15] 145 = 560)) (by decide : step^[15] 560 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_35 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 35 + 7) ∧ step^[p] (step^[t] (27 * 35 + 7)) = step^[t] (27 * 35 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 952 = 16340) (by decide : step^[15] 16340 = 6951794)) (by decide : step^[15] 6951794 = 118282060)) (by decide : step^[15] 118282060 = 80500810)) (by decide : step^[15] 80500810 = 438301)) (by decide : step^[15] 438301 = 7457619)) (by decide : step^[15] 7457619 = 25377710)) (by decide : step^[15] 25377710 = 2158955725)) (by decide : step^[15] 2158955725 = 11754800)) (by decide : step^[15] 11754800 = 1600035)) (by decide : step^[15] 1600035 = 5444820)) (by decide : step^[15] 5444820 = 238)) (by decide : step^[15] 238 = 869)) (by decide : step^[15] 869 = 2968)) (by decide : step^[15] 2968 = 10129)) (by decide : step^[12] 10129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_36 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 36 + 7) ∧ step^[p] (step^[t] (27 * 36 + 7)) = step^[t] (27 * 36 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 979 = 675) (by decide : step^[2] 675 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_37 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 37 + 7) ∧ step^[p] (step^[t] (27 * 37 + 7)) = step^[t] (27 * 37 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1006 = 690) (by decide : step^[15] 690 = 103)) (by decide : step^[8] 103 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_38 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 38 + 7) ∧ step^[p] (step^[t] (27 * 38 + 7)) = step^[t] (27 * 38 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1033 = 3530) (by decide : step^[15] 3530 = 60284)) (by decide : step^[15] 60284 = 205173)) (by decide : step^[14] 205173 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_39 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 39 + 7) ∧ step^[p] (step^[t] (27 * 39 + 7)) = step^[t] (27 * 39 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1060 = 18090) (by decide : step^[15] 18090 = 101)) (by decide : step^[10] 101 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_40 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 40 + 7) ∧ step^[p] (step^[t] (27 * 40 + 7)) = step^[t] (27 * 40 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1087 = 92950) (by decide : step^[15] 92950 = 12655)) (by decide : step^[15] 12655 = 5384475)) (by decide : step^[15] 5384475 = 29320)) (by decide : step^[15] 29320 = 99819)) (by decide : step^[15] 99819 = 2723)) (by decide : step^[13] 2723 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_41 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 41 + 7) ∧ step^[p] (step^[t] (27 * 41 + 7)) = step^[t] (27 * 41 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1114 = 159) (by decide : step^[15] 159 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_42 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 42 + 7) ∧ step^[p] (step^[t] (27 * 42 + 7)) = step^[t] (27 * 42 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1141 = 97360) (by decide : step^[15] 97360 = 13275)) (by decide : step^[15] 13275 = 45394)) (by decide : step^[15] 45394 = 19310544)) (by decide : step^[15] 19310544 = 328561284)) (by decide : step^[15] 328561284 = 44722673)) (by decide : step^[15] 44722673 = 1217509)) (by decide : step^[15] 1217509 = 4143124)) (by decide : step^[15] 4143124 = 70493644)) (by decide : step^[15] 70493644 = 1199419848)) (by decide : step^[15] 1199419848 = 6530445)) (by decide : step^[15] 6530445 = 888910)) (by decide : step^[15] 888910 = 604980)) (by decide : step^[15] 604980 = 133)) (by decide : step^[15] 133 = 2419)) (by decide : step^[15] 2419 = 8250)) (by decide : step^[15] 8250 = 5628)) (by decide : step^[10] 5628 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_43 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 43 + 7) ∧ step^[p] (step^[t] (27 * 43 + 7)) = step^[t] (27 * 43 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1168 = 798) (by decide : step^[15] 798 = 111)) (by decide : step^[14] 111 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_44 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 44 + 7) ∧ step^[p] (step^[t] (27 * 44 + 7)) = step^[t] (27 * 44 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1195 = 4124) (by decide : step^[15] 4124 = 2820)) (by decide : step^[15] 2820 = 1950)) (by decide : step^[15] 1950 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_45 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 45 + 7) ∧ step^[p] (step^[t] (27 * 45 + 7)) = step^[t] (27 * 45 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1222 = 173) (by decide : step^[15] 173 = 794)) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_46 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 46 + 7) ∧ step^[p] (step^[t] (27 * 46 + 7)) = step^[t] (27 * 46 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1249 = 21319) (by decide : step^[15] 21319 = 362799)) (by decide : step^[15] 362799 = 9935)) (by decide : step^[15] 9935 = 1394)) (by decide : step^[15] 1394 = 195)) (by decide : step^[15] 195 = 34)) (by decide : step^[10] 34 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_47 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 47 + 7) ∧ step^[p] (step^[t] (27 * 47 + 7)) = step^[t] (27 * 47 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1276 = 175) (by decide : step^[15] 175 = 169)) (by decide : step^[7] 169 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_48 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 48 + 7) ∧ step^[p] (step^[t] (27 * 48 + 7)) = step^[t] (27 * 48 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1303 = 895) (by decide : step^[15] 895 = 59)) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_49 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 49 + 7) ∧ step^[p] (step^[t] (27 * 49 + 7)) = step^[t] (27 * 49 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1330 = 22784) (by decide : step^[15] 22784 = 624)) (by decide : step^[15] 624 = 450)) (by decide : step^[4] 450 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_50 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 50 + 7) ∧ step^[p] (step^[t] (27 * 50 + 7)) = step^[t] (27 * 50 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1357 = 23169) (by decide : step^[15] 23169 = 3158)) (by decide : step^[15] 3158 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_51 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 51 + 7) ∧ step^[p] (step^[t] (27 * 51 + 7)) = step^[t] (27 * 51 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1384 = 4723) (by decide : step^[15] 4723 = 16144)) (by decide : step^[15] 16144 = 11000)) (by decide : step^[15] 11000 = 37445)) (by decide : step^[15] 37445 = 127440)) (by decide : step^[15] 127440 = 10)) (by decide : step^[12] 10 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_52 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 52 + 7) ∧ step^[p] (step^[t] (27 * 52 + 7)) = step^[t] (27 * 52 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1411 = 24069) (by decide : step^[15] 24069 = 669)) (by decide : step^[15] 669 = 485)) (by decide : step^[15] 485 = 2210)) (by decide : step^[2] 2210 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_53 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 53 + 7) ∧ step^[p] (step^[t] (27 * 53 + 7)) = step^[t] (27 * 53 + 7) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 1438 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_54 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 54 + 7) ∧ step^[p] (step^[t] (27 * 54 + 7)) = step^[t] (27 * 54 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1465 = 125100) (by decide : step^[15] 125100 = 17049)) (by decide : step^[15] 17049 = 485)) (by decide : step^[15] 485 = 2210)) (by decide : step^[2] 2210 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_55 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 55 + 7) ∧ step^[p] (step^[t] (27 * 55 + 7)) = step^[t] (27 * 55 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1492 = 127225) (by decide : step^[15] 127225 = 432960)) (by decide : step^[15] 432960 = 11790)) (by decide : step^[9] 11790 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_56 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 56 + 7) ∧ step^[p] (step^[t] (27 * 56 + 7)) = step^[t] (27 * 56 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1519 = 43) (by decide : step^[15] 43 = 4034)) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_57 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 57 + 7) ∧ step^[p] (step^[t] (27 * 57 + 7)) = step^[t] (27 * 57 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1546 = 5275) (by decide : step^[15] 5275 = 3595)) (by decide : step^[15] 3595 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_58 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 58 + 7) ∧ step^[p] (step^[t] (27 * 58 + 7)) = step^[t] (27 * 58 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1573 = 26909) (by decide : step^[15] 26909 = 18335)) (by decide : step^[15] 18335 = 62410)) (by decide : step^[15] 62410 = 42480)) (by decide : step^[15] 42480 = 19)) (by decide : step^[11] 19 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_59 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 59 + 7) ∧ step^[p] (step^[t] (27 * 59 + 7)) = step^[t] (27 * 59 + 7) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1600 = 5475) (by decide : step^[15] 5475 = 754)) (by decide : step^[15] 754 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 7) ∧ step^[p] (step^[t] (27 * q + 7)) = step^[t] (27 * q + 7) := by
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
private theorem exists_block_20_39 (q : ℕ) (hlo : 20 ≤ q) (hhi : q ≤ 39) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 7) ∧ step^[p] (step^[t] (27 * q + 7)) = step^[t] (27 * q + 7) := by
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
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
private theorem exists_block_40_59 (q : ℕ) (hlo : 40 ≤ q) (hhi : q ≤ 59) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 7) ∧ step^[p] (step^[t] (27 * q + 7)) = step^[t] (27 * q + 7) := by
  interval_cases q
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 59) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 7) ∧ step^[p] (step^[t] (27 * q + 7)) = step^[t] (27 * q + 7) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge q 40 with h40 | h40
  · exact exists_block_20_39 q h20 (Nat.lt_succ_iff.mp h40)
  exact exists_block_40_59 q h40 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1600 → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 7 := by omega
  have hqle : n / 27 ≤ 59 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1.H1 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 1600 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H4_R1_H1_R1
