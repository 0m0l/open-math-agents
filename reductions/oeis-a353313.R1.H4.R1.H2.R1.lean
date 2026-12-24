import OMAReductions.R_oeis_a353313_R1_H4_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 1582 with n ≡ 16 (mod 27) of H2 of oeis-a353313.R1.H4.R1.
  The leftover is the same statement for n > 1582.
-/

namespace OMA.R_oeis_a353313_R1_H4_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 16) ∧ step^[p] (step^[t] (27 * 0 + 16)) = step^[t] (27 * 0 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[4] 16 = 144) (by decide : step^[6] 144 = 144)
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 16) ∧ step^[p] (step^[t] (27 * 1 + 16)) = step^[t] (27 * 1 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 43 = 4034) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 16) ∧ step^[p] (step^[t] (27 * 2 + 16)) = step^[t] (27 * 2 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 70 = 31144) (by decide : step^[15] 31144 = 4249)) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 16) ∧ step^[p] (step^[t] (27 * 3 + 16)) = step^[t] (27 * 3 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97 = 1725) (by decide : step^[15] 1725 = 244)) (by decide : step^[15] 244 = 935)) (by decide : step^[15] 935 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 16) ∧ step^[p] (step^[t] (27 * 4 + 16)) = step^[t] (27 * 4 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 124 = 90) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 16) ∧ step^[p] (step^[t] (27 * 5 + 16)) = step^[t] (27 * 5 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 151 = 560) (by decide : step^[15] 560 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 16) ∧ step^[p] (step^[t] (27 * 6 + 16)) = step^[t] (27 * 6 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 178 = 625) (by decide : step^[15] 625 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 16) ∧ step^[p] (step^[t] (27 * 7 + 16)) = step^[t] (27 * 7 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 205 = 145) (by decide : step^[15] 145 = 560)) (by decide : step^[15] 560 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 16) ∧ step^[p] (step^[t] (27 * 8 + 16)) = step^[t] (27 * 8 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 232 = 4034) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 16) ∧ step^[p] (step^[t] (27 * 9 + 16)) = step^[t] (27 * 9 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 259 = 185) (by decide : step^[15] 185 = 169)) (by decide : step^[7] 169 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 16) ∧ step^[p] (step^[t] (27 * 10 + 16)) = step^[t] (27 * 10 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 286 = 999) (by decide : step^[15] 999 = 35)) (by decide : step^[1] 35 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 16) ∧ step^[p] (step^[t] (27 * 11 + 16)) = step^[t] (27 * 11 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 313 = 5379) (by decide : step^[15] 5379 = 91723)) (by decide : step^[15] 91723 = 12500)) (by decide : step^[15] 12500 = 1725)) (by decide : step^[15] 1725 = 244)) (by decide : step^[15] 244 = 935)) (by decide : step^[15] 935 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 16) ∧ step^[p] (step^[t] (27 * 12 + 16)) = step^[t] (27 * 12 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 340 = 29225) (by decide : step^[4] 29225 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 16) ∧ step^[p] (step^[t] (27 * 13 + 16)) = step^[t] (27 * 13 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 367 = 1294) (by decide : step^[15] 1294 = 185)) (by decide : step^[15] 185 = 169)) (by decide : step^[7] 169 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 16) ∧ step^[p] (step^[t] (27 * 14 + 16)) = step^[t] (27 * 14 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 394 = 6810) (by decide : step^[10] 6810 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 16) ∧ step^[p] (step^[t] (27 * 15 + 16)) = step^[t] (27 * 15 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 421 = 1450) (by decide : step^[15] 1450 = 4949)) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 16) ∧ step^[p] (step^[t] (27 * 16 + 16)) = step^[t] (27 * 16 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[12] 448 = 69) (by decide : step^[3] 69 = 69)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 16) ∧ step^[p] (step^[t] (27 * 17 + 16)) = step^[t] (27 * 17 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[5] 475 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 16) ∧ step^[p] (step^[t] (27 * 18 + 16)) = step^[t] (27 * 18 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 502 = 8610) (by decide : step^[15] 8610 = 1175)) (by decide : step^[15] 1175 = 4034)) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 16) ∧ step^[p] (step^[t] (27 * 19 + 16)) = step^[t] (27 * 19 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 529 = 45394) (by decide : step^[15] 45394 = 19310544)) (by decide : step^[15] 19310544 = 328561284)) (by decide : step^[15] 328561284 = 44722673)) (by decide : step^[15] 44722673 = 1217509)) (by decide : step^[15] 1217509 = 4143124)) (by decide : step^[15] 4143124 = 70493644)) (by decide : step^[15] 70493644 = 1199419848)) (by decide : step^[15] 1199419848 = 6530445)) (by decide : step^[15] 6530445 = 888910)) (by decide : step^[15] 888910 = 604980)) (by decide : step^[15] 604980 = 133)) (by decide : step^[15] 133 = 2419)) (by decide : step^[15] 2419 = 8250)) (by decide : step^[15] 8250 = 5628)) (by decide : step^[10] 5628 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 16) ∧ step^[p] (step^[t] (27 * 20 + 16)) = step^[t] (27 * 20 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 556 = 1905) (by decide : step^[15] 1905 = 162810)) (by decide : step^[15] 162810 = 909)) (by decide : step^[12] 909 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 16) ∧ step^[p] (step^[t] (27 * 21 + 16)) = step^[t] (27 * 21 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 583 = 20934) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[15] 36747 = 125290)) (by decide : step^[15] 125290 = 85278)) (by decide : step^[13] 85278 = 20934))
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 16) ∧ step^[p] (step^[t] (27 * 22 + 16)) = step^[t] (27 * 22 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 610 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 16) ∧ step^[p] (step^[t] (27 * 23 + 16)) = step^[t] (27 * 23 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 637 = 10935) (by decide : step^[4] 10935 = 135)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 16) ∧ step^[p] (step^[t] (27 * 24 + 16)) = step^[t] (27 * 24 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 664 = 56749) (by decide : step^[15] 56749 = 193150)) (by decide : step^[15] 193150 = 657309)) (by decide : step^[15] 657309 = 447435)) (by decide : step^[15] 447435 = 2460)) (by decide : step^[15] 2460 = 210169)) (by decide : step^[15] 210169 = 3576029)) (by decide : step^[15] 3576029 = 60844683)) (by decide : step^[15] 60844683 = 41409885)) (by decide : step^[15] 41409885 = 1127325)) (by decide : step^[15] 1127325 = 3836228)) (by decide : step^[15] 3836228 = 326359475)) (by decide : step^[15] 326359475 = 222114789)) (by decide : step^[15] 222114789 = 1209344)) (by decide : step^[15] 1209344 = 4115335)) (by decide : step^[15] 4115335 = 112035)) (by decide : step^[15] 112035 = 125)) (by decide : step^[15] 125 = 11210)) (by decide : step^[15] 11210 = 7644)) (by decide : step^[15] 7644 = 1043)) (by decide : step^[7] 1043 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 16) ∧ step^[p] (step^[t] (27 * 25 + 16)) = step^[t] (27 * 25 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 691 = 2394) (by decide : step^[15] 2394 = 333)) (by decide : step^[15] 333 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 16) ∧ step^[p] (step^[t] (27 * 26 + 16)) = step^[t] (27 * 26 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 718 = 494) (by decide : step^[15] 494 = 1725)) (by decide : step^[15] 1725 = 244)) (by decide : step^[15] 244 = 935)) (by decide : step^[15] 935 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 16) ∧ step^[p] (step^[t] (27 * 27 + 16)) = step^[t] (27 * 27 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 745 = 515) (by decide : step^[15] 515 = 1794)) (by decide : step^[15] 1794 = 11)) (by decide : step^[3] 11 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 16) ∧ step^[p] (step^[t] (27 * 28 + 16)) = step^[t] (27 * 28 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 772 = 2669) (by decide : step^[15] 2669 = 1825)) (by decide : step^[15] 1825 = 1259)) (by decide : step^[15] 1259 = 869)) (by decide : step^[15] 869 = 2968)) (by decide : step^[15] 2968 = 10129)) (by decide : step^[12] 10129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 16) ∧ step^[p] (step^[t] (27 * 29 + 16)) = step^[t] (27 * 29 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 799 = 13659) (by decide : step^[15] 13659 = 46560)) (by decide : step^[15] 46560 = 31710)) (by decide : step^[15] 31710 = 539860)) (by decide : step^[15] 539860 = 367428)) (by decide : step^[15] 367428 = 50059)) (by decide : step^[15] 50059 = 852019)) (by decide : step^[15] 852019 = 14496819)) (by decide : step^[15] 14496819 = 1973260)) (by decide : step^[15] 1973260 = 268595)) (by decide : step^[15] 268595 = 36570)) (by decide : step^[15] 36570 = 201)) (by decide : step^[15] 201 = 30)) (by decide : step^[13] 30 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 16) ∧ step^[p] (step^[t] (27 * 30 + 16)) = step^[t] (27 * 30 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 826 = 70585) (by decide : step^[15] 70585 = 9610)) (by decide : step^[15] 9610 = 1319)) (by decide : step^[15] 1319 = 8)) (by decide : step^[1] 8 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 16) ∧ step^[p] (step^[t] (27 * 31 + 16)) = step^[t] (27 * 31 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 853 = 2950) (by decide : step^[15] 2950 = 2010)) (by decide : step^[15] 2010 = 285)) (by decide : step^[8] 285 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 16) ∧ step^[p] (step^[t] (27 * 32 + 16)) = step^[t] (27 * 32 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[14] 880 = 225519) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_33 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 33 + 16) ∧ step^[p] (step^[t] (27 * 33 + 16)) = step^[t] (27 * 33 + 16) :=
  mk_cycle (by omega) (by decide) (by decide : step^[14] 907 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_34 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 34 + 16) ∧ step^[p] (step^[t] (27 * 34 + 16)) = step^[t] (27 * 34 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 934 = 644) (by decide : step^[15] 644 = 99)) (by decide : step^[5] 99 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_35 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 35 + 16) ∧ step^[p] (step^[t] (27 * 35 + 16)) = step^[t] (27 * 35 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 961 = 16415) (by decide : step^[15] 16415 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_36 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 36 + 16) ∧ step^[p] (step^[t] (27 * 36 + 16)) = step^[t] (27 * 36 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 988 = 16884) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_37 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 37 + 16) ∧ step^[p] (step^[t] (27 * 37 + 16)) = step^[t] (27 * 37 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1015 = 715) (by decide : step^[15] 715 = 499)) (by decide : step^[15] 499 = 74)) (by decide : step^[15] 74 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_38 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 38 + 16) ∧ step^[p] (step^[t] (27 * 38 + 16)) = step^[t] (27 * 38 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1042 = 444478) (by decide : step^[15] 444478 = 60519)) (by decide : step^[15] 60519 = 206144)) (by decide : step^[15] 206144 = 5616)) (by decide : step^[15] 5616 = 160)) (by decide : step^[6] 160 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_39 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 39 + 16) ∧ step^[p] (step^[t] (27 * 39 + 16)) = step^[t] (27 * 39 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1069 = 3650) (by decide : step^[15] 3650 = 310799)) (by decide : step^[15] 310799 = 5288165)) (by decide : step^[15] 5288165 = 5765)) (by decide : step^[15] 5765 = 790)) (by decide : step^[15] 790 = 24)) (by decide : step^[2] 24 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_40 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 40 + 16) ∧ step^[p] (step^[t] (27 * 40 + 16)) = step^[t] (27 * 40 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1096 = 159) (by decide : step^[15] 159 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_41 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 41 + 16) ∧ step^[p] (step^[t] (27 * 41 + 16)) = step^[t] (27 * 41 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1123 = 31) (by decide : step^[15] 31 = 1325)) (by decide : step^[3] 1325 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_42 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 42 + 16) ∧ step^[p] (step^[t] (27 * 42 + 16)) = step^[t] (27 * 42 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1150 = 490450) (by decide : step^[15] 490450 = 66769)) (by decide : step^[15] 66769 = 45475)) (by decide : step^[15] 45475 = 3869034)) (by decide : step^[15] 3869034 = 526645)) (by decide : step^[15] 526645 = 1792150)) (by decide : step^[15] 1792150 = 30492784)) (by decide : step^[15] 30492784 = 20752894)) (by decide : step^[15] 20752894 = 2824825)) (by decide : step^[15] 2824825 = 15394)) (by decide : step^[15] 15394 = 52445)) (by decide : step^[15] 52445 = 892435)) (by decide : step^[15] 892435 = 4860)) (by decide : step^[4] 4860 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_43 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 43 + 16) ∧ step^[p] (step^[t] (27 * 43 + 16)) = step^[t] (27 * 43 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1177 = 4020) (by decide : step^[15] 4020 = 553)) (by decide : step^[15] 553 = 1934)) (by decide : step^[15] 1934 = 58)) (by decide : step^[6] 58 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_44 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 44 + 16) ∧ step^[p] (step^[t] (27 * 44 + 16)) = step^[t] (27 * 44 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1204 = 513600) (by decide : step^[15] 513600 = 69935)) (by decide : step^[15] 69935 = 47669)) (by decide : step^[15] 47669 = 4055590)) (by decide : step^[15] 4055590 = 110410)) (by decide : step^[15] 110410 = 9393169)) (by decide : step^[15] 9393169 = 255719)) (by decide : step^[15] 255719 = 174053)) (by decide : step^[15] 174053 = 2961519)) (by decide : step^[15] 2961519 = 80625)) (by decide : step^[15] 80625 = 274444)) (by decide : step^[15] 274444 = 4669610)) (by decide : step^[15] 4669610 = 15890335)) (by decide : step^[15] 15890335 = 54073520)) (by decide : step^[15] 54073520 = 7360315)) (by decide : step^[15] 7360315 = 125232723)) (by decide : step^[15] 125232723 = 5455)) (by decide : step^[15] 5455 = 159)) (by decide : step^[15] 159 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_45 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 45 + 16) ∧ step^[p] (step^[t] (27 * 45 + 16)) = step^[t] (27 * 45 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1231 = 841) (by decide : step^[9] 841 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_46 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 46 + 16) ∧ step^[p] (step^[t] (27 * 46 + 16)) = step^[t] (27 * 46 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1258 = 4319) (by decide : step^[15] 4319 = 598)) (by decide : step^[15] 598 = 20)) (by decide : step^[2] 20 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_47 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 47 + 16) ∧ step^[p] (step^[t] (27 * 47 + 16)) = step^[t] (27 * 47 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1285 = 178) (by decide : step^[15] 178 = 625)) (by decide : step^[15] 625 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_48 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 48 + 16) ∧ step^[p] (step^[t] (27 * 48 + 16)) = step^[t] (27 * 48 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1312 = 559434) (by decide : step^[15] 559434 = 9518694)) (by decide : step^[15] 9518694 = 10374)) (by decide : step^[15] 10374 = 1419)) (by decide : step^[15] 1419 = 39)) (by decide : step^[4] 39 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_49 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 49 + 16) ∧ step^[p] (step^[t] (27 * 49 + 16)) = step^[t] (27 * 49 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1339 = 37) (by decide : step^[13] 37 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_50 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 50 + 16) ∧ step^[p] (step^[t] (27 * 50 + 16)) = step^[t] (27 * 50 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1366 = 116559) (by decide : step^[15] 116559 = 3225)) (by decide : step^[15] 3225 = 99)) (by decide : step^[5] 99 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_51 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 51 + 16) ∧ step^[p] (step^[t] (27 * 51 + 16)) = step^[t] (27 * 51 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1393 = 118794) (by decide : step^[15] 118794 = 404285)) (by decide : step^[15] 404285 = 6878805)) (by decide : step^[15] 6878805 = 23408044)) (by decide : step^[15] 23408044 = 398278100)) (by decide : step^[15] 398278100 = 271061400)) (by decide : step^[15] 271061400 = 184479960)) (by decide : step^[15] 184479960 = 25110795)) (by decide : step^[15] 25110795 = 136720)) (by decide : step^[15] 136720 = 11631445)) (by decide : step^[15] 11631445 = 197904219)) (by decide : step^[15] 197904219 = 5387619)) (by decide : step^[15] 5387619 = 235)) (by decide : step^[15] 235 = 4085)) (by decide : step^[11] 4085 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_52 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 52 + 16) ∧ step^[p] (step^[t] (27 * 52 + 16)) = step^[t] (27 * 52 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1420 = 24270) (by decide : step^[15] 24270 = 413600)) (by decide : step^[15] 413600 = 1407473)) (by decide : step^[15] 1407473 = 119738434)) (by decide : step^[15] 119738434 = 130388)) (by decide : step^[15] 130388 = 2218644)) (by decide : step^[15] 2218644 = 1510020)) (by decide : step^[15] 1510020 = 205559)) (by decide : step^[15] 205559 = 1120)) (by decide : step^[15] 1120 = 3835)) (by decide : step^[15] 3835 = 326794)) (by decide : step^[15] 326794 = 8900)) (by decide : step^[15] 8900 = 1223)) (by decide : step^[13] 1223 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_53 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 53 + 16) ∧ step^[p] (step^[t] (27 * 53 + 16)) = step^[t] (27 * 53 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1447 = 24673) (by decide : step^[15] 24673 = 3360)) (by decide : step^[15] 3360 = 2300)) (by decide : step^[15] 2300 = 196075)) (by decide : step^[15] 196075 = 26700)) (by decide : step^[15] 26700 = 3669)) (by decide : step^[14] 3669 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_54 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 54 + 16) ∧ step^[p] (step^[t] (27 * 54 + 16)) = step^[t] (27 * 54 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1474 = 1020) (by decide : step^[15] 1020 = 17534)) (by decide : step^[5] 17534 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_55 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 55 + 16) ∧ step^[p] (step^[t] (27 * 55 + 16)) = step^[t] (27 * 55 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1501 = 1029) (by decide : step^[15] 1029 = 3540)) (by decide : step^[15] 3540 = 2434)) (by decide : step^[15] 2434 = 1678)) (by decide : step^[15] 1678 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_56 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 56 + 16) ∧ step^[p] (step^[t] (27 * 56 + 16)) = step^[t] (27 * 56 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1528 = 651200) (by decide : step^[15] 651200 = 55399715)) (by decide : step^[15] 55399715 = 1508173)) (by decide : step^[15] 1508173 = 5132210)) (by decide : step^[15] 5132210 = 3492910)) (by decide : step^[15] 3492910 = 2377224)) (by decide : step^[15] 2377224 = 1617960)) (by decide : step^[15] 1617960 = 44060)) (by decide : step^[15] 44060 = 149965)) (by decide : step^[15] 149965 = 102069)) (by decide : step^[15] 102069 = 2799)) (by decide : step^[15] 2799 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_57 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 57 + 16) ∧ step^[p] (step^[t] (27 * 57 + 16)) = step^[t] (27 * 57 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1555 = 1075) (by decide : step^[15] 1075 = 33)) (by decide : step^[4] 33 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_58 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 58 + 16) ∧ step^[p] (step^[t] (27 * 58 + 16)) = step^[t] (27 * 58 + 16) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1582 = 219) (by decide : step^[15] 219 = 810)) (by decide : step^[15] 810 = 3685)) (by decide : step^[1] 3685 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 16) ∧ step^[p] (step^[t] (27 * q + 16)) = step^[t] (27 * q + 16) := by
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
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 16) ∧ step^[p] (step^[t] (27 * q + 16)) = step^[t] (27 * q + 16) := by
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
private theorem exists_block_40_58 (q : ℕ) (hlo : 40 ≤ q) (hhi : q ≤ 58) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 16) ∧ step^[p] (step^[t] (27 * q + 16)) = step^[t] (27 * q + 16) := by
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

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 58) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 16) ∧ step^[p] (step^[t] (27 * q + 16)) = step^[t] (27 * q + 16) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge q 40 with h40 | h40
  · exact exists_block_20_39 q h20 (Nat.lt_succ_iff.mp h40)
  exact exists_block_40_58 q h40 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1582 → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 1582 < n → n % 27 = 16 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 16 := by omega
  have hqle : n / 27 ≤ 58 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1.H2 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 1582 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H4_R1_H2_R1
