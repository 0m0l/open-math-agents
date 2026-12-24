import OMAReductions.R_oeis_a353313_R1_H3_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 1256 with n ≡ 14 (mod 27) of H2 of oeis-a353313.R1.H3.R1.
  The leftover is the same statement for n > 1256.
-/

namespace OMA.R_oeis_a353313_R1_H3_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 14) ∧ step^[p] (step^[t] (27 * 0 + 14)) = step^[t] (27 * 0 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[3] 14 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 14) ∧ step^[p] (step^[t] (27 * 1 + 14)) = step^[t] (27 * 1 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 41 = 18685) (by decide : step^[15] 18685 = 2548)) (by decide : step^[15] 2548 = 1740)) (by decide : step^[6] 1740 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 14) ∧ step^[p] (step^[t] (27 * 2 + 14)) = step^[t] (27 * 2 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 68 = 50) (by decide : step^[2] 50 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 14) ∧ step^[p] (step^[t] (27 * 3 + 14)) = step^[t] (27 * 3 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 95 = 144) (by decide : step^[6] 144 = 144)
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 14) ∧ step^[p] (step^[t] (27 * 4 + 14)) = step^[t] (27 * 4 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 122 = 435) (by decide : step^[15] 435 = 335)) (by decide : step^[15] 335 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 14) ∧ step^[p] (step^[t] (27 * 5 + 14)) = step^[t] (27 * 5 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 149 = 520) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 14) ∧ step^[p] (step^[t] (27 * 6 + 14)) = step^[t] (27 * 6 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 176 = 619) (by decide : step^[15] 619 = 435)) (by decide : step^[15] 435 = 335)) (by decide : step^[15] 335 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 14) ∧ step^[p] (step^[t] (27 * 7 + 14)) = step^[t] (27 * 7 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 203 = 17534) (by decide : step^[5] 17534 = 225519)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 14) ∧ step^[p] (step^[t] (27 * 8 + 14)) = step^[t] (27 * 8 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 230 = 174) (by decide : step^[7] 174 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 14) ∧ step^[p] (step^[t] (27 * 9 + 14)) = step^[t] (27 * 9 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 257 = 185) (by decide : step^[15] 185 = 169)) (by decide : step^[7] 169 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 14) ∧ step^[p] (step^[t] (27 * 10 + 14)) = step^[t] (27 * 10 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[6] 284 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 14) ∧ step^[p] (step^[t] (27 * 11 + 14)) = step^[t] (27 * 11 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 311 = 5341) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 14) ∧ step^[p] (step^[t] (27 * 12 + 14)) = step^[t] (27 * 12 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 338 = 10) (by decide : step^[12] 10 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 14) ∧ step^[p] (step^[t] (27 * 13 + 14)) = step^[t] (27 * 13 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 365 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 14) ∧ step^[p] (step^[t] (27 * 14 + 14)) = step^[t] (27 * 14 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 392 = 1353) (by decide : step^[15] 1353 = 933)) (by decide : step^[15] 933 = 16023)) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 14) ∧ step^[p] (step^[t] (27 * 15 + 14)) = step^[t] (27 * 15 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 419 = 1450) (by decide : step^[15] 1450 = 4949)) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 14) ∧ step^[p] (step^[t] (27 * 16 + 14)) = step^[t] (27 * 16 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 446 = 308) (by decide : step^[15] 308 = 1075)) (by decide : step^[15] 1075 = 33)) (by decide : step^[4] 33 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 14) ∧ step^[p] (step^[t] (27 * 17 + 14)) = step^[t] (27 * 17 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 473 = 13) (by decide : step^[3] 13 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 14) ∧ step^[p] (step^[t] (27 * 18 + 14)) = step^[t] (27 * 18 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 500 = 348) (by decide : step^[15] 348 = 10)) (by decide : step^[12] 10 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 14) ∧ step^[p] (step^[t] (27 * 19 + 14)) = step^[t] (27 * 19 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[15] 527 = 225519) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (by decide : step^[15] 20934 = 34)) (by decide : step^[15] 34 = 3165)) (by decide : step^[15] 3165 = 1349825)) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519))
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 14) ∧ step^[p] (step^[t] (27 * 20 + 14)) = step^[t] (27 * 20 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 554 = 9544) (by decide : step^[15] 9544 = 32509)) (by decide : step^[15] 32509 = 4428)) (by decide : step^[15] 4428 = 619)) (by decide : step^[15] 619 = 435)) (by decide : step^[15] 435 = 335)) (by decide : step^[15] 335 = 28840)) (by decide : step^[15] 28840 = 19684)) (by decide : step^[15] 19684 = 540)) (by decide : step^[2] 540 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_21 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 21 + 14) ∧ step^[p] (step^[t] (27 * 21 + 14)) = step^[t] (27 * 21 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[14] 581 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_22 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 22 + 14) ∧ step^[p] (step^[t] (27 * 22 + 14)) = step^[t] (27 * 22 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 608 = 428) (by decide : step^[15] 428 = 298)) (by decide : step^[15] 298 = 43)) (by decide : step^[15] 43 = 4034)) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_23 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 23 + 14) ∧ step^[p] (step^[t] (27 * 23 + 14)) = step^[t] (27 * 23 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 635 = 54270) (by decide : step^[15] 54270 = 303)) (by decide : step^[11] 303 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_24 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 24 + 14) ∧ step^[p] (step^[t] (27 * 24 + 14)) = step^[t] (27 * 24 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 662 = 2325) (by decide : step^[15] 2325 = 65)) (by decide : step^[15] 65 = 59)) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_25 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 25 + 14) ∧ step^[p] (step^[t] (27 * 25 + 14)) = step^[t] (27 * 25 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 689 = 1471350) (by decide : step^[15] 1471350 = 40060)) (by decide : step^[15] 40060 = 27284)) (by decide : step^[15] 27284 = 2321419)) (by decide : step^[15] 2321419 = 1579935)) (by decide : step^[15] 1579935 = 5376450)) (by decide : step^[15] 5376450 = 18295669)) (by decide : step^[15] 18295669 = 12451735)) (by decide : step^[15] 12451735 = 1694894)) (by decide : step^[15] 1694894 = 9235)) (by decide : step^[15] 9235 = 157335)) (by decide : step^[15] 157335 = 535460)) (by decide : step^[15] 535460 = 14580)) (by decide : step^[5] 14580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_26 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 26 + 14) ∧ step^[p] (step^[t] (27 * 26 + 14)) = step^[t] (27 * 26 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 716 = 2473) (by decide : step^[15] 2473 = 8460)) (by decide : step^[15] 8460 = 1169)) (by decide : step^[15] 1169 = 4034)) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_27 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 27 + 14) ∧ step^[p] (step^[t] (27 * 27 + 14)) = step^[t] (27 * 27 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 743 = 317809) (by decide : step^[15] 317809 = 43260)) (by decide : step^[15] 43260 = 29460)) (by decide : step^[15] 29460 = 501424)) (by decide : step^[15] 501424 = 1706325)) (by decide : step^[15] 1706325 = 5806560)) (by decide : step^[15] 5806560 = 19759319)) (by decide : step^[15] 19759319 = 13447869)) (by decide : step^[15] 13447869 = 1830480)) (by decide : step^[15] 1830480 = 9969)) (by decide : step^[15] 9969 = 169919)) (by decide : step^[15] 169919 = 578294)) (by decide : step^[15] 578294 = 78723)) (by decide : step^[8] 78723 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_28 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 28 + 14) ∧ step^[p] (step^[t] (27 * 28 + 14)) = step^[t] (27 * 28 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 770 = 534) (by decide : step^[15] 534 = 374)) (by decide : step^[15] 374 = 270)) (by decide : step^[15] 270 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_29 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 29 + 14) ∧ step^[p] (step^[t] (27 * 29 + 14)) = step^[t] (27 * 29 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 797 = 13669) (by decide : step^[15] 13669 = 373)) (by decide : step^[15] 373 = 269)) (by decide : step^[5] 269 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_30 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 30 + 14) ∧ step^[p] (step^[t] (27 * 30 + 14)) = step^[t] (27 * 30 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 824 = 119) (by decide : step^[15] 119 = 51909)) (by decide : step^[15] 51909 = 7084)) (by decide : step^[15] 7084 = 969)) (by decide : step^[4] 969 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_31 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 31 + 14) ∧ step^[p] (step^[t] (27 * 31 + 14)) = step^[t] (27 * 31 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 851 = 72810) (by decide : step^[15] 72810 = 248159)) (by decide : step^[15] 248159 = 4222419)) (by decide : step^[15] 4222419 = 71843059)) (by decide : step^[15] 71843059 = 391164)) (by decide : step^[15] 391164 = 1331185)) (by decide : step^[15] 1331185 = 4530060)) (by decide : step^[15] 4530060 = 123334)) (by decide : step^[15] 123334 = 3360)) (by decide : step^[15] 3360 = 2300)) (by decide : step^[15] 2300 = 196075)) (by decide : step^[15] 196075 = 26700)) (by decide : step^[15] 26700 = 3669)) (by decide : step^[14] 3669 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_32 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 32 + 14) ∧ step^[p] (step^[t] (27 * 32 + 14)) = step^[t] (27 * 32 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 878 = 75059) (by decide : step^[15] 75059 = 10228)) (by decide : step^[15] 10228 = 290)) (by decide : step^[15] 290 = 1325)) (by decide : step^[3] 1325 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_33 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 33 + 14) ∧ step^[p] (step^[t] (27 * 33 + 14)) = step^[t] (27 * 33 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 905 = 3098) (by decide : step^[15] 3098 = 10575)) (by decide : step^[15] 10575 = 1450)) (by decide : step^[15] 1450 = 4949)) (by decide : step^[15] 4949 = 16884)) (by decide : step^[11] 16884 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_34 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 34 + 14) ∧ step^[p] (step^[t] (27 * 34 + 14)) = step^[t] (27 * 34 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 932 = 644) (by decide : step^[15] 644 = 99)) (by decide : step^[5] 99 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_35 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 35 + 14) ∧ step^[p] (step^[t] (27 * 35 + 14)) = step^[t] (27 * 35 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 959 = 3284) (by decide : step^[15] 3284 = 451)) (by decide : step^[15] 451 = 311)) (by decide : step^[15] 311 = 5341)) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_36 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 36 + 14) ∧ step^[p] (step^[t] (27 * 36 + 14)) = step^[t] (27 * 36 + 14) :=
  mk_cycle (by omega) (by decide) (by decide : step^[15] 986 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_37 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 37 + 14) ∧ step^[p] (step^[t] (27 * 37 + 14)) = step^[t] (27 * 37 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1013 = 86424) (by decide : step^[15] 86424 = 1471350)) (by decide : step^[15] 1471350 = 40060)) (by decide : step^[15] 40060 = 27284)) (by decide : step^[15] 27284 = 2321419)) (by decide : step^[15] 2321419 = 1579935)) (by decide : step^[15] 1579935 = 5376450)) (by decide : step^[15] 5376450 = 18295669)) (by decide : step^[15] 18295669 = 12451735)) (by decide : step^[15] 12451735 = 1694894)) (by decide : step^[15] 1694894 = 9235)) (by decide : step^[15] 9235 = 157335)) (by decide : step^[15] 157335 = 535460)) (by decide : step^[15] 535460 = 14580)) (by decide : step^[5] 14580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_38 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 38 + 14) ∧ step^[p] (step^[t] (27 * 38 + 14)) = step^[t] (27 * 38 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1040 = 3553) (by decide : step^[15] 3553 = 302590)) (by decide : step^[15] 302590 = 8244)) (by decide : step^[15] 8244 = 1135)) (by decide : step^[10] 1135 = 15)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15 = 2048) (by decide : step^[15] 2048 = 174935)) (by decide : step^[15] 174935 = 595300)) (by decide : step^[15] 595300 = 81185)) (by decide : step^[15] 81185 = 276294)) (by decide : step^[15] 276294 = 7534)) (by decide : step^[13] 7534 = 15))
private theorem exists_39 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 39 + 14) ∧ step^[p] (step^[t] (27 * 39 + 14)) = step^[t] (27 * 39 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1067 = 735) (by decide : step^[15] 735 = 63294)) (by decide : step^[15] 63294 = 349)) (by decide : step^[15] 349 = 50)) (by decide : step^[2] 50 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_40 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 40 + 14) ∧ step^[p] (step^[t] (27 * 40 + 14)) = step^[t] (27 * 40 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1094 = 754) (by decide : step^[15] 754 = 520)) (by decide : step^[15] 520 = 8904)) (by decide : step^[15] 8904 = 6076)) (by decide : step^[13] 6076 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_41 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 41 + 14) ∧ step^[p] (step^[t] (27 * 41 + 14)) = step^[t] (27 * 41 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1121 = 19125) (by decide : step^[15] 19125 = 2610)) (by decide : step^[15] 2610 = 475)) (by decide : step^[5] 475 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_42 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 42 + 14) ∧ step^[p] (step^[t] (27 * 42 + 14)) = step^[t] (27 * 42 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1148 = 3935) (by decide : step^[6] 3935 = 135)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_43 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 43 + 14) ∧ step^[p] (step^[t] (27 * 43 + 14)) = step^[t] (27 * 43 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1175 = 4034) (by decide : step^[15] 4034 = 2750)) (by decide : step^[15] 2750 = 1876)) (by decide : step^[9] 1876 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_44 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 44 + 14) ∧ step^[p] (step^[t] (27 * 44 + 14)) = step^[t] (27 * 44 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1202 = 20544) (by decide : step^[15] 20544 = 2805)) (by decide : step^[15] 2805 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_45 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 45 + 14) ∧ step^[p] (step^[t] (27 * 45 + 14)) = step^[t] (27 * 45 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1229 = 4198) (by decide : step^[15] 4198 = 71544)) (by decide : step^[15] 71544 = 6087269)) (by decide : step^[15] 6087269 = 103572435)) (by decide : step^[15] 103572435 = 14097960)) (by decide : step^[15] 14097960 = 76769)) (by decide : step^[15] 76769 = 2091)) (by decide : step^[15] 2091 = 310)) (by decide : step^[15] 310 = 284)) (by decide : step^[6] 284 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_46 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 46 + 14) ∧ step^[p] (step^[t] (27 * 46 + 14)) = step^[t] (27 * 46 + 14) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1256 = 860) (by decide : step^[15] 860 = 598)) (by decide : step^[15] 598 = 20)) (by decide : step^[2] 20 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 14) ∧ step^[p] (step^[t] (27 * q + 14)) = step^[t] (27 * q + 14) := by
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
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 14) ∧ step^[p] (step^[t] (27 * q + 14)) = step^[t] (27 * q + 14) := by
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
private theorem exists_block_40_46 (q : ℕ) (hlo : 40 ≤ q) (hhi : q ≤ 46) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 14) ∧ step^[p] (step^[t] (27 * q + 14)) = step^[t] (27 * q + 14) := by
  interval_cases q
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 46) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 14) ∧ step^[p] (step^[t] (27 * q + 14)) = step^[t] (27 * q + 14) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge q 40 with h40 | h40
  · exact exists_block_20_39 q h20 (Nat.lt_succ_iff.mp h40)
  exact exists_block_40_46 q h40 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1256 → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 1256 < n → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 14 := by omega
  have hqle : n / 27 ≤ 46 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1.H2 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 1256 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H3_R1_H2_R1
