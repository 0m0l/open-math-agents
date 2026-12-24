import OMAReductions.R_oeis_a353313_R1_H2_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 1604 with n ≡ 11 (mod 27) of H2 of oeis-a353313.R1.H2.R1.
  The leftover is the same statement for n > 1604.
-/

namespace OMA.R_oeis_a353313_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 11) ∧ step^[p] (step^[t] (27 * 0 + 11)) = step^[t] (27 * 0 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[3] 11 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 11) ∧ step^[p] (step^[t] (27 * 1 + 11)) = step^[t] (27 * 1 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 38 = 34) (by decide : step^[10] 34 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 11) ∧ step^[p] (step^[t] (27 * 2 + 11)) = step^[t] (27 * 2 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 65 = 59) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 11) ∧ step^[p] (step^[t] (27 * 3 + 11)) = step^[t] (27 * 3 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 92 = 70) (by decide : step^[15] 70 = 31144)) (by decide : step^[15] 31144 = 4249)) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 11) ∧ step^[p] (step^[t] (27 * 4 + 11)) = step^[t] (27 * 4 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 119 = 51909) (by decide : step^[15] 51909 = 7084)) (by decide : step^[15] 7084 = 969)) (by decide : step^[4] 969 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 11) ∧ step^[p] (step^[t] (27 * 5 + 11)) = step^[t] (27 * 5 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 146 = 63294) (by decide : step^[15] 63294 = 349)) (by decide : step^[15] 349 = 50)) (by decide : step^[2] 50 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 11) ∧ step^[p] (step^[t] (27 * 6 + 11)) = step^[t] (27 * 6 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 173 = 794) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 11) ∧ step^[p] (step^[t] (27 * 7 + 11)) = step^[t] (27 * 7 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 200 = 17303) (by decide : step^[15] 17303 = 11809)) (by decide : step^[15] 11809 = 323)) (by decide : step^[3] 323 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 11) ∧ step^[p] (step^[t] (27 * 8 + 11)) = step^[t] (27 * 8 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 227 = 97685) (by decide : step^[15] 97685 = 544)) (by decide : step^[13] 544 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 11) ∧ step^[p] (step^[t] (27 * 9 + 11)) = step^[t] (27 * 9 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 254 = 935) (by decide : step^[15] 935 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 11) ∧ step^[p] (step^[t] (27 * 10 + 11)) = step^[t] (27 * 10 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[10] 281 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 11) ∧ step^[p] (step^[t] (27 * 11 + 11)) = step^[t] (27 * 11 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 308 = 1075) (by decide : step^[15] 1075 = 33)) (by decide : step^[4] 33 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 11) ∧ step^[p] (step^[t] (27 * 12 + 11)) = step^[t] (27 * 12 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 335 = 28840) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 11) ∧ step^[p] (step^[t] (27 * 13 + 11)) = step^[t] (27 * 13 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 362 = 155060) (by decide : step^[15] 155060 = 4224)) (by decide : step^[9] 4224 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 11) ∧ step^[p] (step^[t] (27 * 14 + 11)) = step^[t] (27 * 14 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 389 = 6725) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 11) ∧ step^[p] (step^[t] (27 * 15 + 11)) = step^[t] (27 * 15 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 416 = 69) (by decide : step^[3] 69 = 69)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 11) ∧ step^[p] (step^[t] (27 * 16 + 11)) = step^[t] (27 * 16 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 443 = 305) (by decide : step^[11] 305 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 11) ∧ step^[p] (step^[t] (27 * 17 + 11)) = step^[t] (27 * 17 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 470 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 11) ∧ step^[p] (step^[t] (27 * 18 + 11)) = step^[t] (27 * 18 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 497 = 341) (by decide : step^[15] 341 = 1200)) (by decide : step^[15] 1200 = 173)) (by decide : step^[15] 173 = 794)) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 11) ∧ step^[p] (step^[t] (27 * 19 + 11)) = step^[t] (27 * 19 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 524 = 1793) (by decide : step^[15] 1793 = 152874)) (by decide : step^[15] 152874 = 20835)) (by decide : step^[15] 20835 = 575)) (by decide : step^[15] 575 = 409)) (by decide : step^[15] 409 = 1560)) (by decide : step^[15] 1560 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 11) ∧ step^[p] (step^[t] (27 * 20 + 11)) = step^[t] (27 * 20 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 551 = 1894) (by decide : step^[9] 1894 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 11) ∧ step^[p] (step^[t] (27 * 21 + 11)) = step^[t] (27 * 21 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 578 = 5) (by decide : step^[13] 5 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 11) ∧ step^[p] (step^[t] (27 * 22 + 11)) = step^[t] (27 * 22 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 605 = 258435) (by decide : step^[15] 258435 = 1408)) (by decide : step^[8] 1408 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 11) ∧ step^[p] (step^[t] (27 * 23 + 11)) = step^[t] (27 * 23 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 632 = 1349825) (by decide : step^[5] 1349825 = 17358894)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17358894 = 3785) (by decide : step^[15] 3785 = 64451)) (by decide : step^[15] 64451 = 43875)) (by decide : step^[15] 43875 = 240)) (by decide : step^[15] 240 = 1325)) (by decide : step^[15] 1325 = 22669)) (by decide : step^[13] 22669 = 17358894))
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 11) ∧ step^[p] (step^[t] (27 * 24 + 11)) = step^[t] (27 * 24 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 659 = 2270) (by decide : step^[9] 2270 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 11) ∧ step^[p] (step^[t] (27 * 25 + 11)) = step^[t] (27 * 25 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 686 = 95) (by decide : step^[7] 95 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 11) ∧ step^[p] (step^[t] (27 * 26 + 11)) = step^[t] (27 * 26 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 713 = 60934) (by decide : step^[15] 60934 = 41480)) (by decide : step^[15] 41480 = 3529409)) (by decide : step^[15] 3529409 = 12010320)) (by decide : step^[15] 12010320 = 8174044)) (by decide : step^[15] 8174044 = 5563120)) (by decide : step^[15] 5563120 = 94654294)) (by decide : step^[15] 94654294 = 515361)) (by decide : step^[15] 515361 = 2808)) (by decide : step^[15] 2808 = 19)) (by decide : step^[11] 19 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 11) ∧ step^[p] (step^[t] (27 * 27 + 11)) = step^[t] (27 * 27 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 740 = 510) (by decide : step^[10] 510 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 11) ∧ step^[p] (step^[t] (27 * 28 + 11)) = step^[t] (27 * 28 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 767 = 2644) (by decide : step^[15] 2644 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 11) ∧ step^[p] (step^[t] (27 * 29 + 11)) = step^[t] (27 * 29 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[4] 794 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 11) ∧ step^[p] (step^[t] (27 * 30 + 11)) = step^[t] (27 * 30 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 821 = 2820) (by decide : step^[15] 2820 = 1950)) (by decide : step^[15] 1950 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 11) ∧ step^[p] (step^[t] (27 * 31 + 11)) = step^[t] (27 * 31 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 848 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 11) ∧ step^[p] (step^[t] (27 * 32 + 11)) = step^[t] (27 * 32 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 875 = 2990) (by decide : step^[15] 2990 = 50958)) (by decide : step^[15] 50958 = 6945)) (by decide : step^[15] 6945 = 960)) (by decide : step^[15] 960 = 684)) (by decide : step^[15] 684 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_33 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 33 + 11) ∧ step^[p] (step^[t] (27 * 33 + 11)) = step^[t] (27 * 33 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 902 = 129) (by decide : step^[15] 129 = 2419)) (by decide : step^[15] 2419 = 8250)) (by decide : step^[15] 8250 = 5628)) (by decide : step^[10] 5628 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_34 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 34 + 11) ∧ step^[p] (step^[t] (27 * 34 + 11)) = step^[t] (27 * 34 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 929 = 635) (by decide : step^[15] 635 = 54270)) (by decide : step^[15] 54270 = 303)) (by decide : step^[11] 303 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_35 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 35 + 11) ∧ step^[p] (step^[t] (27 * 35 + 11)) = step^[t] (27 * 35 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 956 = 3269) (by decide : step^[15] 3269 = 11210)) (by decide : step^[15] 11210 = 7644)) (by decide : step^[15] 7644 = 1043)) (by decide : step^[7] 1043 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_36 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 36 + 11) ∧ step^[p] (step^[t] (27 * 36 + 11)) = step^[t] (27 * 36 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 983 = 675) (by decide : step^[2] 675 = 75)) (by decide : step^[3] 75 = 75)
private theorem exists_37 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 37 + 11) ∧ step^[p] (step^[t] (27 * 37 + 11)) = step^[t] (27 * 37 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1010 = 86145) (by decide : step^[15] 86145 = 2349)) (by decide : step^[7] 2349 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_38 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 38 + 11) ∧ step^[p] (step^[t] (27 * 38 + 11)) = step^[t] (27 * 38 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 1037 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_39 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 39 + 11) ∧ step^[p] (step^[t] (27 * 39 + 11)) = step^[t] (27 * 39 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1064 = 3645) (by decide : step^[3] 3645 = 135)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_40 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 40 + 11) ∧ step^[p] (step^[t] (27 * 40 + 11)) = step^[t] (27 * 40 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1091 = 745) (by decide : step^[15] 745 = 515)) (by decide : step^[15] 515 = 1794)) (by decide : step^[15] 1794 = 11)) (by decide : step^[3] 11 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_41 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 41 + 11) ∧ step^[p] (step^[t] (27 * 41 + 11)) = step^[t] (27 * 41 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1118 = 159) (by decide : step^[15] 159 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_42 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 42 + 11) ∧ step^[p] (step^[t] (27 * 42 + 11)) = step^[t] (27 * 42 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1145 = 160) (by decide : step^[6] 160 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_43 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 43 + 11) ∧ step^[p] (step^[t] (27 * 43 + 11)) = step^[t] (27 * 43 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1172 = 20034) (by decide : step^[15] 20034 = 111)) (by decide : step^[14] 111 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_44 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 44 + 11) ∧ step^[p] (step^[t] (27 * 44 + 11)) = step^[t] (27 * 44 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1199 = 825) (by decide : step^[15] 825 = 575)) (by decide : step^[15] 575 = 409)) (by decide : step^[15] 409 = 1560)) (by decide : step^[15] 1560 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_45 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 45 + 11) ∧ step^[p] (step^[t] (27 * 45 + 11)) = step^[t] (27 * 45 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1226 = 850) (by decide : step^[15] 850 = 117)) (by decide : step^[5] 117 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_46 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 46 + 11) ∧ step^[p] (step^[t] (27 * 46 + 11)) = step^[t] (27 * 46 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1253 = 21369) (by decide : step^[15] 21369 = 72790)) (by decide : step^[15] 72790 = 1238710)) (by decide : step^[15] 1238710 = 54)) (by decide : step^[15] 54 = 2210)) (by decide : step^[2] 2210 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_47 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 47 + 11) ∧ step^[p] (step^[t] (27 * 47 + 11)) = step^[t] (27 * 47 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1280 = 4409) (by decide : step^[14] 4409 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_48 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 48 + 11) ∧ step^[p] (step^[t] (27 * 48 + 11)) = step^[t] (27 * 48 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1307 = 895) (by decide : step^[15] 895 = 59)) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_49 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 49 + 11) ∧ step^[p] (step^[t] (27 * 49 + 11)) = step^[t] (27 * 49 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1334 = 4553) (by decide : step^[15] 4553 = 15520)) (by decide : step^[15] 15520 = 10570)) (by decide : step^[15] 10570 = 899769)) (by decide : step^[15] 899769 = 122476)) (by decide : step^[15] 122476 = 83434)) (by decide : step^[15] 83434 = 1420034)) (by decide : step^[15] 1420034 = 4832273)) (by decide : step^[15] 4832273 = 3288769)) (by decide : step^[15] 3288769 = 447660)) (by decide : step^[15] 447660 = 12190)) (by decide : step^[15] 12190 = 67)) (by decide : step^[15] 67 = 10)) (by decide : step^[12] 10 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_50 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 50 + 11) ∧ step^[p] (step^[t] (27 * 50 + 11)) = step^[t] (27 * 50 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[10] 1361 = 225519) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_51 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 51 + 11) ∧ step^[p] (step^[t] (27 * 51 + 11)) = step^[t] (27 * 51 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1388 = 960) (by decide : step^[15] 960 = 684)) (by decide : step^[15] 684 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_52 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 52 + 11) ∧ step^[p] (step^[t] (27 * 52 + 11)) = step^[t] (27 * 52 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 1415 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_53 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 53 + 11) ∧ step^[p] (step^[t] (27 * 53 + 11)) = step^[t] (27 * 53 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1442 = 122975) (by decide : step^[15] 122975 = 16744)) (by decide : step^[15] 16744 = 2285)) (by decide : step^[15] 2285 = 1569)) (by decide : step^[15] 1569 = 1085)) (by decide : step^[15] 1085 = 18685)) (by decide : step^[15] 18685 = 2548)) (by decide : step^[15] 2548 = 1740)) (by decide : step^[6] 1740 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_54 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 54 + 11) ∧ step^[p] (step^[t] (27 * 54 + 11)) = step^[t] (27 * 54 + 11) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 1469 = 225519) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_55 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 55 + 11) ∧ step^[p] (step^[t] (27 * 55 + 11)) = step^[t] (27 * 55 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1496 = 25560) (by decide : step^[15] 25560 = 87085)) (by decide : step^[15] 87085 = 296394)) (by decide : step^[15] 296394 = 5043174)) (by decide : step^[15] 5043174 = 17161559)) (by decide : step^[15] 17161559 = 58399400)) (by decide : step^[15] 58399400 = 39745700)) (by decide : step^[15] 39745700 = 676256700)) (by decide : step^[15] 676256700 = 147285)) (by decide : step^[15] 147285 = 165)) (by decide : step^[15] 165 = 794)) (by decide : step^[4] 794 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_56 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 56 + 11) ∧ step^[p] (step^[t] (27 * 56 + 11)) = step^[t] (27 * 56 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1523 = 5210) (by decide : step^[15] 5210 = 6)) (by decide : step^[15] 6 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_57 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 57 + 11) ∧ step^[p] (step^[t] (27 * 57 + 11)) = step^[t] (27 * 57 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1550 = 1060) (by decide : step^[15] 1060 = 18090)) (by decide : step^[15] 18090 = 101)) (by decide : step^[10] 101 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_58 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 58 + 11) ∧ step^[p] (step^[t] (27 * 58 + 11)) = step^[t] (27 * 58 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1577 = 26909) (by decide : step^[15] 26909 = 18335)) (by decide : step^[15] 18335 = 62410)) (by decide : step^[15] 62410 = 42480)) (by decide : step^[15] 42480 = 19)) (by decide : step^[11] 19 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_59 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 59 + 11) ∧ step^[p] (step^[t] (27 * 59 + 11)) = step^[t] (27 * 59 + 11) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1604 = 27360) (by decide : step^[15] 27360 = 30)) (by decide : step^[13] 30 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 11) ∧ step^[p] (step^[t] (27 * q + 11)) = step^[t] (27 * q + 11) := by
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
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 11) ∧ step^[p] (step^[t] (27 * q + 11)) = step^[t] (27 * q + 11) := by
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
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 11) ∧ step^[p] (step^[t] (27 * q + 11)) = step^[t] (27 * q + 11) := by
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
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 11) ∧ step^[p] (step^[t] (27 * q + 11)) = step^[t] (27 * q + 11) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge q 40 with h40 | h40
  · exact exists_block_20_39 q h20 (Nat.lt_succ_iff.mp h40)
  exact exists_block_40_59 q h40 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1604 → n % 27 = 11 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 1604 < n → n % 27 = 11 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 11 := by omega
  have hqle : n / 27 ≤ 59 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H2_R1.H2 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 1604 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H2_R1_H2_R1
