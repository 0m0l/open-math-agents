import OMAReductions.R_oeis_a401314_R2_H1_R1
import Mathlib

/-
  Explicit iteration counts for 0 ≤ i ≤ 150 of H2 of oeis-a401314.R2.H1.R1.
  The leftover is the same statement for i > 150.
-/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_0 : ∃ t : ℕ, step^[t] (2 * (54 * 0 + 17)) = 2 :=
  ⟨6, by decide⟩
private theorem exists_1 : ∃ t : ℕ, step^[t] (2 * (54 * 1 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 142 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_2 : ∃ t : ℕ, step^[t] (2 * (54 * 2 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 250 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_3 : ∃ t : ℕ, step^[t] (2 * (54 * 3 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 358 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_4 : ∃ t : ℕ, step^[t] (2 * (54 * 4 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 466 = 502) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_5 : ∃ t : ℕ, step^[t] (2 * (54 * 5 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 574 = 25) (by decide : step^[15] 25 = 2))⟩
private theorem exists_6 : ∃ t : ℕ, step^[t] (2 * (54 * 6 + 17)) = 2 :=
  ⟨4, by decide⟩
private theorem exists_7 : ∃ t : ℕ, step^[t] (2 * (54 * 7 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 790 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_8 : ∃ t : ℕ, step^[t] (2 * (54 * 8 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 898 = 970) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_9 : ∃ t : ℕ, step^[t] (2 * (54 * 9 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 1006 = 2158) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_10 : ∃ t : ℕ, step^[t] (2 * (54 * 10 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1114 = 50) (by decide : step^[15] 50 = 2))⟩
private theorem exists_11 : ∃ t : ℕ, step^[t] (2 * (54 * 11 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1222 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_12 : ∃ t : ℕ, step^[t] (2 * (54 * 12 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1330 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_13 : ∃ t : ℕ, step^[t] (2 * (54 * 13 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1438 = 6154) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_14 : ∃ t : ℕ, step^[t] (2 * (54 * 14 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1546 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_15 : ∃ t : ℕ, step^[t] (2 * (54 * 15 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1654 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_16 : ∃ t : ℕ, step^[t] (2 * (54 * 16 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1762 = 80) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_17 : ∃ t : ℕ, step^[t] (2 * (54 * 17 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1870 = 41) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_18 : ∃ t : ℕ, step^[t] (2 * (54 * 18 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1978 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_19 : ∃ t : ℕ, step^[t] (2 * (54 * 19 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2086 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_20 : ∃ t : ℕ, step^[t] (2 * (54 * 20 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2194 = 195) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_21 : ∃ t : ℕ, step^[t] (2 * (54 * 21 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2302 = 4920) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_22 : ∃ t : ℕ, step^[t] (2 * (54 * 22 + 17)) = 2 :=
  ⟨9, by decide⟩
private theorem exists_23 : ∃ t : ℕ, step^[t] (2 * (54 * 23 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2518 = 1346) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_24 : ∃ t : ℕ, step^[t] (2 * (54 * 24 + 17)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_25 : ∃ t : ℕ, step^[t] (2 * (54 * 25 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2734 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_26 : ∃ t : ℕ, step^[t] (2 * (54 * 26 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2842 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_27 : ∃ t : ℕ, step^[t] (2 * (54 * 27 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2950 = 3158) (by decide : step^[15] 3158 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_28 : ∃ t : ℕ, step^[t] (2 * (54 * 28 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3058 = 818) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_29 : ∃ t : ℕ, step^[t] (2 * (54 * 29 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3166 = 3383) (by decide : step^[15] 3383 = 43366)) (by decide : step^[15] 43366 = 3860)) (by decide : step^[15] 3860 = 98962)) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_30 : ∃ t : ℕ, step^[t] (2 * (54 * 30 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3274 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_31 : ∃ t : ℕ, step^[t] (2 * (54 * 31 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3382 = 3614) (by decide : step^[15] 3614 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_32 : ∃ t : ℕ, step^[t] (2 * (54 * 32 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3490 = 1870) (by decide : step^[15] 1870 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_33 : ∃ t : ℕ, step^[t] (2 * (54 * 33 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3598 = 320) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_34 : ∃ t : ℕ, step^[t] (2 * (54 * 34 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3706 = 330) (by decide : step^[15] 330 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_35 : ∃ t : ℕ, step^[t] (2 * (54 * 35 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3814 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_36 : ∃ t : ℕ, step^[t] (2 * (54 * 36 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3922 = 4191) (by decide : step^[15] 4191 = 4476)) (by decide : step^[15] 4476 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_37 : ∃ t : ℕ, step^[t] (2 * (54 * 37 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4030 = 717) (by decide : step^[15] 717 = 1534)) (by decide : step^[15] 1534 = 6560)) (by decide : step^[15] 6560 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_38 : ∃ t : ℕ, step^[t] (2 * (54 * 38 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4138 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_39 : ∃ t : ℕ, step^[t] (2 * (54 * 39 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4246 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_40 : ∃ t : ℕ, step^[t] (2 * (54 * 40 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4354 = 48) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_41 : ∃ t : ℕ, step^[t] (2 * (54 * 41 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4462 = 9538) (by decide : step^[15] 9538 = 1274)) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_42 : ∃ t : ℕ, step^[t] (2 * (54 * 42 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4570 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_43 : ∃ t : ℕ, step^[t] (2 * (54 * 43 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4678 = 418) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_44 : ∃ t : ℕ, step^[t] (2 * (54 * 44 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4786 = 1282) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_45 : ∃ t : ℕ, step^[t] (2 * (54 * 45 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4894 = 218) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_46 : ∃ t : ℕ, step^[t] (2 * (54 * 46 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5002 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_47 : ∃ t : ℕ, step^[t] (2 * (54 * 47 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5110 = 227) (by decide : step^[15] 227 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_48 : ∃ t : ℕ, step^[t] (2 * (54 * 48 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5218 = 2794) (by decide : step^[15] 2794 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_49 : ∃ t : ℕ, step^[t] (2 * (54 * 49 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5326 = 5690) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_50 : ∃ t : ℕ, step^[t] (2 * (54 * 50 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5434 = 2906) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_51 : ∃ t : ℕ, step^[t] (2 * (54 * 51 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5542 = 494) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_52 : ∃ t : ℕ, step^[t] (2 * (54 * 52 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5650 = 1509) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_53 : ∃ t : ℕ, step^[t] (2 * (54 * 53 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5758 = 12302) (by decide : step^[15] 12302 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_54 : ∃ t : ℕ, step^[t] (2 * (54 * 54 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5866 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_55 : ∃ t : ℕ, step^[t] (2 * (54 * 55 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5974 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_56 : ∃ t : ℕ, step^[t] (2 * (54 * 56 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6082 = 3250) (by decide : step^[15] 3250 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_57 : ∃ t : ℕ, step^[t] (2 * (54 * 57 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6190 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_58 : ∃ t : ℕ, step^[t] (2 * (54 * 58 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6298 = 562) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_59 : ∃ t : ℕ, step^[t] (2 * (54 * 59 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6406 = 143) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_60 : ∃ t : ℕ, step^[t] (2 * (54 * 60 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6514 = 3482) (by decide : step^[15] 3482 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_61 : ∃ t : ℕ, step^[t] (2 * (54 * 61 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6622 = 14147) (by decide : step^[15] 14147 = 3777)) (by decide : step^[15] 3777 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_62 : ∃ t : ℕ, step^[t] (2 * (54 * 62 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6730 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_63 : ∃ t : ℕ, step^[t] (2 * (54 * 63 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6838 = 7306) (by decide : step^[15] 7306 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_64 : ∃ t : ℕ, step^[t] (2 * (54 * 64 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6946 = 310) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_65 : ∃ t : ℕ, step^[t] (2 * (54 * 65 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7054 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_66 : ∃ t : ℕ, step^[t] (2 * (54 * 66 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7162 = 1275) (by decide : step^[15] 1275 = 2726)) (by decide : step^[15] 2726 = 11662)) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_67 : ∃ t : ℕ, step^[t] (2 * (54 * 67 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7270 = 1295) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_68 : ∃ t : ℕ, step^[t] (2 * (54 * 68 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7378 = 15766) (by decide : step^[15] 15766 = 16846)) (by decide : step^[15] 16846 = 749)) (by decide : step^[15] 749 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_69 : ∃ t : ℕ, step^[t] (2 * (54 * 69 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7486 = 15992) (by decide : step^[15] 15992 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_70 : ∃ t : ℕ, step^[t] (2 * (54 * 70 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7594 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_71 : ∃ t : ℕ, step^[t] (2 * (54 * 71 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7702 = 171) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_72 : ∃ t : ℕ, step^[t] (2 * (54 * 72 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7810 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_73 : ∃ t : ℕ, step^[t] (2 * (54 * 73 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7918 = 706) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_74 : ∃ t : ℕ, step^[t] (2 * (54 * 74 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8026 = 357) (by decide : step^[14] 357 = 2))⟩
private theorem exists_75 : ∃ t : ℕ, step^[t] (2 * (54 * 75 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8134 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_76 : ∃ t : ℕ, step^[t] (2 * (54 * 76 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8242 = 183) (by decide : step^[15] 183 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_77 : ∃ t : ℕ, step^[t] (2 * (54 * 77 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8350 = 743) (by decide : step^[15] 743 = 1589)) (by decide : step^[15] 1589 = 424)) (by decide : step^[15] 424 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_78 : ∃ t : ℕ, step^[t] (2 * (54 * 78 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8458 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_79 : ∃ t : ℕ, step^[t] (2 * (54 * 79 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8566 = 762) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_80 : ∃ t : ℕ, step^[t] (2 * (54 * 80 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8674 = 98) (by decide : step^[15] 98 = 2))⟩
private theorem exists_81 : ∃ t : ℕ, step^[t] (2 * (54 * 81 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8782 = 9382) (by decide : step^[15] 9382 = 1670)) (by decide : step^[15] 1670 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_82 : ∃ t : ℕ, step^[t] (2 * (54 * 82 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8890 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_83 : ∃ t : ℕ, step^[t] (2 * (54 * 83 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8998 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_84 : ∃ t : ℕ, step^[t] (2 * (54 * 84 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9106 = 2434) (by decide : step^[15] 2434 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_85 : ∃ t : ℕ, step^[t] (2 * (54 * 85 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9214 = 39365) (by decide : step^[15] 39365 = 84077)) (by decide : step^[15] 84077 = 44892)) (by decide : step^[15] 44892 = 11985)) (by decide : step^[15] 11985 = 533)) (by decide : step^[15] 533 = 143)) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_86 : ∃ t : ℕ, step^[t] (2 * (54 * 86 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9322 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_87 : ∃ t : ℕ, step^[t] (2 * (54 * 87 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9430 = 5038) (by decide : step^[15] 5038 = 5386)) (by decide : step^[15] 5386 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_88 : ∃ t : ℕ, step^[t] (2 * (54 * 88 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9538 = 1274) (by decide : step^[15] 1274 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_89 : ∃ t : ℕ, step^[t] (2 * (54 * 89 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9646 = 429) (by decide : step^[15] 429 = 2758)) (by decide : step^[15] 2758 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_90 : ∃ t : ℕ, step^[t] (2 * (54 * 90 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9754 = 218) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_91 : ∃ t : ℕ, step^[t] (2 * (54 * 91 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 9862 = 219) (by decide : step^[15] 219 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_92 : ∃ t : ℕ, step^[t] (2 * (54 * 92 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9970 = 5325) (by decide : step^[15] 5325 = 11375)) (by decide : step^[15] 11375 = 24296)) (by decide : step^[15] 24296 = 270)) (by decide : step^[15] 270 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_93 : ∃ t : ℕ, step^[t] (2 * (54 * 93 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10078 = 898) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_94 : ∃ t : ℕ, step^[t] (2 * (54 * 94 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 10186 = 454) (by decide : step^[6] 454 = 2))⟩
private theorem exists_95 : ∃ t : ℕ, step^[t] (2 * (54 * 95 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10294 = 10995) (by decide : step^[15] 10995 = 11742)) (by decide : step^[15] 11742 = 25082)) (by decide : step^[15] 25082 = 2232)) (by decide : step^[15] 2232 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_96 : ∃ t : ℕ, step^[t] (2 * (54 * 96 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10402 = 926) (by decide : step^[15] 926 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_97 : ∃ t : ℕ, step^[t] (2 * (54 * 97 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10510 = 11230) (by decide : step^[15] 11230 = 11994)) (by decide : step^[15] 11994 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_98 : ∃ t : ℕ, step^[t] (2 * (54 * 98 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10618 = 5674) (by decide : step^[15] 5674 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_99 : ∃ t : ℕ, step^[t] (2 * (54 * 99 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10726 = 477) (by decide : step^[15] 477 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_100 : ∃ t : ℕ, step^[t] (2 * (54 * 100 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 10834 = 23146) (by decide : step^[15] 23146 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_101 : ∃ t : ℕ, step^[t] (2 * (54 * 101 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10942 = 974) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_102 : ∃ t : ℕ, step^[t] (2 * (54 * 102 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11050 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_103 : ∃ t : ℕ, step^[t] (2 * (54 * 103 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 11158 = 248) (by decide : step^[12] 248 = 2))⟩
private theorem exists_104 : ∃ t : ℕ, step^[t] (2 * (54 * 104 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11266 = 3010) (by decide : step^[15] 3010 = 1610)) (by decide : step^[11] 1610 = 2))⟩
private theorem exists_105 : ∃ t : ℕ, step^[t] (2 * (54 * 105 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11374 = 48598) (by decide : step^[15] 48598 = 2162)) (by decide : step^[15] 2162 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_106 : ∃ t : ℕ, step^[t] (2 * (54 * 106 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11482 = 1022) (by decide : step^[15] 1022 = 4373)) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_107 : ∃ t : ℕ, step^[t] (2 * (54 * 107 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11590 = 1032) (by decide : step^[15] 1032 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_108 : ∃ t : ℕ, step^[t] (2 * (54 * 108 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11698 = 521) (by decide : step^[15] 521 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_109 : ∃ t : ℕ, step^[t] (2 * (54 * 109 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11806 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_110 : ∃ t : ℕ, step^[t] (2 * (54 * 110 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11914 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_111 : ∃ t : ℕ, step^[t] (2 * (54 * 111 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 12022 = 3210) (by decide : step^[11] 3210 = 2))⟩
private theorem exists_112 : ∃ t : ℕ, step^[t] (2 * (54 * 112 + 17)) = 2 :=
  ⟨12, by decide⟩
private theorem exists_113 : ∃ t : ℕ, step^[t] (2 * (54 * 113 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12238 = 544) (by decide : step^[15] 544 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_114 : ∃ t : ℕ, step^[t] (2 * (54 * 114 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12346 = 550) (by decide : step^[15] 550 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_115 : ∃ t : ℕ, step^[t] (2 * (54 * 115 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12454 = 1108) (by decide : step^[15] 1108 = 28430)) (by decide : step^[15] 28430 = 1265)) (by decide : step^[15] 1265 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_116 : ∃ t : ℕ, step^[t] (2 * (54 * 116 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 12562 = 13418) (by decide : step^[15] 13418 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_117 : ∃ t : ℕ, step^[t] (2 * (54 * 117 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12670 = 1127) (by decide : step^[15] 1127 = 2409)) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_118 : ∃ t : ℕ, step^[t] (2 * (54 * 118 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12778 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_119 : ∃ t : ℕ, step^[t] (2 * (54 * 119 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 12886 = 573) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_120 : ∃ t : ℕ, step^[t] (2 * (54 * 120 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12994 = 3470) (by decide : step^[15] 3470 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_121 : ∃ t : ℕ, step^[t] (2 * (54 * 121 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13102 = 48) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_122 : ∃ t : ℕ, step^[t] (2 * (54 * 122 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13210 = 294) (by decide : step^[15] 294 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_123 : ∃ t : ℕ, step^[t] (2 * (54 * 123 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13318 = 593) (by decide : step^[15] 593 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_124 : ∃ t : ℕ, step^[t] (2 * (54 * 124 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13426 = 3586) (by decide : step^[15] 3586 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_125 : ∃ t : ℕ, step^[t] (2 * (54 * 125 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13534 = 7227) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_126 : ∃ t : ℕ, step^[t] (2 * (54 * 126 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13642 = 29158) (by decide : step^[15] 29158 = 1297)) (by decide : step^[15] 1297 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_127 : ∃ t : ℕ, step^[t] (2 * (54 * 127 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13750 = 29374) (by decide : step^[15] 29374 = 5228)) (by decide : step^[15] 5228 = 465)) (by decide : step^[15] 465 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_128 : ∃ t : ℕ, step^[t] (2 * (54 * 128 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13858 = 617) (by decide : step^[15] 617 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_129 : ∃ t : ℕ, step^[t] (2 * (54 * 129 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13966 = 7458) (by decide : step^[15] 7458 = 332)) (by decide : step^[15] 332 = 358)) (by decide : step^[15] 358 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_130 : ∃ t : ℕ, step^[t] (2 * (54 * 130 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14074 = 2506) (by decide : step^[15] 2506 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_131 : ∃ t : ℕ, step^[t] (2 * (54 * 131 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 14182 = 634) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_132 : ∃ t : ℕ, step^[t] (2 * (54 * 132 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14290 = 15263) (by decide : step^[15] 15263 = 2716)) (by decide : step^[15] 2716 = 17414)) (by decide : step^[15] 17414 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_133 : ∃ t : ℕ, step^[t] (2 * (54 * 133 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14398 = 15377) (by decide : step^[15] 15377 = 342)) (by decide : step^[15] 342 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_134 : ∃ t : ℕ, step^[t] (2 * (54 * 134 + 17)) = 2 :=
  ⟨8, by decide⟩
private theorem exists_135 : ∃ t : ℕ, step^[t] (2 * (54 * 135 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14614 = 650) (by decide : step^[15] 650 = 2))⟩
private theorem exists_136 : ∃ t : ℕ, step^[t] (2 * (54 * 136 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14722 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_137 : ∃ t : ℕ, step^[t] (2 * (54 * 137 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14830 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_138 : ∃ t : ℕ, step^[t] (2 * (54 * 138 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 14938 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_139 : ∃ t : ℕ, step^[t] (2 * (54 * 139 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15046 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_140 : ∃ t : ℕ, step^[t] (2 * (54 * 140 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15154 = 1349) (by decide : step^[15] 1349 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_141 : ∃ t : ℕ, step^[t] (2 * (54 * 141 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15262 = 32602) (by decide : step^[15] 32602 = 17414)) (by decide : step^[15] 17414 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_142 : ∃ t : ℕ, step^[t] (2 * (54 * 142 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15370 = 85) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_143 : ∃ t : ℕ, step^[t] (2 * (54 * 143 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15478 = 344) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_144 : ∃ t : ℕ, step^[t] (2 * (54 * 144 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15586 = 350) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_145 : ∃ t : ℕ, step^[t] (2 * (54 * 145 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15694 = 16762) (by decide : step^[15] 16762 = 8954)) (by decide : step^[15] 8954 = 797)) (by decide : step^[15] 797 = 213)) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_146 : ∃ t : ℕ, step^[t] (2 * (54 * 146 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 15802 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_147 : ∃ t : ℕ, step^[t] (2 * (54 * 147 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15910 = 8498) (by decide : step^[15] 8498 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_148 : ∃ t : ℕ, step^[t] (2 * (54 * 148 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16018 = 1426) (by decide : step^[15] 1426 = 2))⟩
private theorem exists_149 : ∃ t : ℕ, step^[t] (2 * (54 * 149 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16126 = 68890) (by decide : step^[15] 68890 = 255)) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_150 : ∃ t : ℕ, step^[t] (2 * (54 * 150 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16234 = 362) (by decide : step^[10] 362 = 2))⟩
private theorem exists_block_0_19 (i : ℕ) (hlo : 0 ≤ i) (hhi : i ≤ 19) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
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
private theorem exists_block_20_39 (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 39) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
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
private theorem exists_block_40_59 (i : ℕ) (hlo : 40 ≤ i) (hhi : i ≤ 59) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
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
private theorem exists_block_60_79 (i : ℕ) (hlo : 60 ≤ i) (hhi : i ≤ 79) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
private theorem exists_block_80_99 (i : ℕ) (hlo : 80 ≤ i) (hhi : i ≤ 99) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
private theorem exists_block_100_119 (i : ℕ) (hlo : 100 ≤ i) (hhi : i ≤ 119) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
private theorem exists_block_120_139 (i : ℕ) (hlo : 120 ≤ i) (hhi : i ≤ 139) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
private theorem exists_block_140_150 (i : ℕ) (hlo : 140 ≤ i) (hhi : i ≤ 150) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  interval_cases i
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150

private theorem exists_of_range (i : ℕ) (hlo : 0 ≤ i) (hN : i ≤ 150) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
  rcases Nat.lt_or_ge i 20 with h20 | h20
  · exact exists_block_0_19 i hlo (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge i 40 with h40 | h40
  · exact exists_block_20_39 i h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge i 60 with h60 | h60
  · exact exists_block_40_59 i h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge i 80 with h80 | h80
  · exact exists_block_60_79 i h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge i 100 with h100 | h100
  · exact exists_block_80_99 i h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge i 120 with h120 | h120
  · exact exists_block_100_119 i h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge i 140 with h140 | h140
  · exact exists_block_120_139 i h120 (Nat.lt_succ_iff.mp h140)
  exact exists_block_140_150 i h140 hN

def H1 : Prop :=
  ∀ i : ℕ, i ≤ 150 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop :=
  ∀ i : ℕ, 150 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hhi
  exact exists_of_range i (Nat.zero_le i) hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1.H2 := by
  intro h1 h2 i
  rcases Nat.lt_or_ge 150 i with h | h
  · exact h2 i h
  · exact h1 i h

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1
