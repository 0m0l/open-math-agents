import OMAReductions.R_oeis_a401314_R2_H2_R1
import Mathlib

/-
  Explicit iteration counts for 0 ≤ i ≤ 150 of H2 of oeis-a401314.R2.H2.R1.
  The leftover is the same statement for i > 150.
-/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_0 : ∃ t : ℕ, step^[t] (2 * (162 * 0 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 322 = 87) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1 : ∃ t : ℕ, step^[t] (2 * (162 * 1 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 646 = 350) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_2 : ∃ t : ℕ, step^[t] (2 * (162 * 2 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 970 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_3 : ∃ t : ℕ, step^[t] (2 * (162 * 3 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1294 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_4 : ∃ t : ℕ, step^[t] (2 * (162 * 4 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1618 = 866) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_5 : ∃ t : ℕ, step^[t] (2 * (162 * 5 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1942 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_6 : ∃ t : ℕ, step^[t] (2 * (162 * 6 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2266 = 4858) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_7 : ∃ t : ℕ, step^[t] (2 * (162 * 7 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2590 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_8 : ∃ t : ℕ, step^[t] (2 * (162 * 8 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2914 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_9 : ∃ t : ℕ, step^[t] (2 * (162 * 9 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3238 = 288) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_10 : ∃ t : ℕ, step^[t] (2 * (162 * 10 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3562 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_11 : ∃ t : ℕ, step^[t] (2 * (162 * 11 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3886 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_12 : ∃ t : ℕ, step^[t] (2 * (162 * 12 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4210 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_13 : ∃ t : ℕ, step^[t] (2 * (162 * 13 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4534 = 4846) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_14 : ∃ t : ℕ, step^[t] (2 * (162 * 14 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4858 = 216) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_15 : ∃ t : ℕ, step^[t] (2 * (162 * 15 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5182 = 230) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_16 : ∃ t : ℕ, step^[t] (2 * (162 * 16 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5506 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_17 : ∃ t : ℕ, step^[t] (2 * (162 * 17 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5830 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_18 : ∃ t : ℕ, step^[t] (2 * (162 * 18 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6154 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_19 : ∃ t : ℕ, step^[t] (2 * (162 * 19 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6478 = 6920) (by decide : step^[15] 6920 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_20 : ∃ t : ℕ, step^[t] (2 * (162 * 20 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6802 = 7270) (by decide : step^[15] 7270 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_21 : ∃ t : ℕ, step^[t] (2 * (162 * 21 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7126 = 7613) (by decide : step^[15] 7613 = 4065)) (by decide : step^[15] 4065 = 4343)) (by decide : step^[15] 4343 = 111334)) (by decide : step^[15] 111334 = 9908)) (by decide : step^[15] 9908 = 21166)) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_22 : ∃ t : ℕ, step^[t] (2 * (162 * 22 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7450 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_23 : ∃ t : ℕ, step^[t] (2 * (162 * 23 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7774 = 346) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_24 : ∃ t : ℕ, step^[t] (2 * (162 * 24 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8098 = 180) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_25 : ∃ t : ℕ, step^[t] (2 * (162 * 25 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8422 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_26 : ∃ t : ℕ, step^[t] (2 * (162 * 26 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8746 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_27 : ∃ t : ℕ, step^[t] (2 * (162 * 27 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9070 = 807) (by decide : step^[15] 807 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_28 : ∃ t : ℕ, step^[t] (2 * (162 * 28 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9394 = 10042) (by decide : step^[15] 10042 = 5366)) (by decide : step^[15] 5366 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_29 : ∃ t : ℕ, step^[t] (2 * (162 * 29 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 9718 = 5190) (by decide : step^[15] 5190 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_30 : ∃ t : ℕ, step^[t] (2 * (162 * 30 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10042 = 5366) (by decide : step^[15] 5366 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_31 : ∃ t : ℕ, step^[t] (2 * (162 * 31 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 10366 = 922) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_32 : ∃ t : ℕ, step^[t] (2 * (162 * 32 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10690 = 11420) (by decide : step^[15] 11420 = 6098)) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_33 : ∃ t : ℕ, step^[t] (2 * (162 * 33 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 11014 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_34 : ∃ t : ℕ, step^[t] (2 * (162 * 34 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11338 = 252) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_35 : ∃ t : ℕ, step^[t] (2 * (162 * 35 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 11662 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_36 : ∃ t : ℕ, step^[t] (2 * (162 * 36 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 11986 = 533) (by decide : step^[15] 533 = 143)) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_37 : ∃ t : ℕ, step^[t] (2 * (162 * 37 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12310 = 548) (by decide : step^[15] 548 = 1174)) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_38 : ∃ t : ℕ, step^[t] (2 * (162 * 38 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12634 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_39 : ∃ t : ℕ, step^[t] (2 * (162 * 39 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 12958 = 27682) (by decide : step^[15] 27682 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_40 : ∃ t : ℕ, step^[t] (2 * (162 * 40 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13282 = 1186) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_41 : ∃ t : ℕ, step^[t] (2 * (162 * 41 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 13606 = 1211) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_42 : ∃ t : ℕ, step^[t] (2 * (162 * 42 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 13930 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_43 : ∃ t : ℕ, step^[t] (2 * (162 * 43 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14254 = 30454) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_44 : ∃ t : ℕ, step^[t] (2 * (162 * 44 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14578 = 7786) (by decide : step^[15] 7786 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_45 : ∃ t : ℕ, step^[t] (2 * (162 * 45 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 14902 = 31832) (by decide : step^[15] 31832 = 4250)) (by decide : step^[15] 4250 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_46 : ∃ t : ℕ, step^[t] (2 * (162 * 46 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 15226 = 1355) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_47 : ∃ t : ℕ, step^[t] (2 * (162 * 47 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15550 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_48 : ∃ t : ℕ, step^[t] (2 * (162 * 48 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 15874 = 178) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_49 : ∃ t : ℕ, step^[t] (2 * (162 * 49 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16198 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_50 : ∃ t : ℕ, step^[t] (2 * (162 * 50 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16522 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_51 : ∃ t : ℕ, step^[t] (2 * (162 * 51 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16846 = 749) (by decide : step^[15] 749 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_52 : ∃ t : ℕ, step^[t] (2 * (162 * 52 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17170 = 9170) (by decide : step^[15] 9170 = 4898)) (by decide : step^[15] 4898 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_53 : ∃ t : ℕ, step^[t] (2 * (162 * 53 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17494 = 32) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_54 : ∃ t : ℕ, step^[t] (2 * (162 * 54 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17818 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_55 : ∃ t : ℕ, step^[t] (2 * (162 * 55 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18142 = 1614) (by decide : step^[15] 1614 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_56 : ∃ t : ℕ, step^[t] (2 * (162 * 56 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18466 = 411) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_57 : ∃ t : ℕ, step^[t] (2 * (162 * 57 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18790 = 1673) (by decide : step^[15] 1673 = 1788)) (by decide : step^[15] 1788 = 478)) (by decide : step^[15] 478 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_58 : ∃ t : ℕ, step^[t] (2 * (162 * 58 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 19114 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_59 : ∃ t : ℕ, step^[t] (2 * (162 * 59 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19438 = 20762) (by decide : step^[15] 20762 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_60 : ∃ t : ℕ, step^[t] (2 * (162 * 60 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19762 = 879) (by decide : step^[15] 879 = 156)) (by decide : step^[15] 156 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_61 : ∃ t : ℕ, step^[t] (2 * (162 * 61 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 20086 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_62 : ∃ t : ℕ, step^[t] (2 * (162 * 62 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20410 = 1817) (by decide : step^[15] 1817 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_63 : ∃ t : ℕ, step^[t] (2 * (162 * 63 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20734 = 44286) (by decide : step^[15] 44286 = 94587)) (by decide : step^[15] 94587 = 50504)) (by decide : step^[15] 50504 = 1123)) (by decide : step^[15] 1123 = 600)) (by decide : step^[15] 600 = 323)) (by decide : step^[15] 323 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_64 : ∃ t : ℕ, step^[t] (2 * (162 * 64 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 21058 = 234) (by decide : step^[12] 234 = 2))⟩
private theorem exists_65 : ∃ t : ℕ, step^[t] (2 * (162 * 65 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21382 = 45682) (by decide : step^[15] 45682 = 24394)) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_66 : ∃ t : ℕ, step^[t] (2 * (162 * 66 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21706 = 483) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_67 : ∃ t : ℕ, step^[t] (2 * (162 * 67 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22030 = 23530) (by decide : step^[15] 23530 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_68 : ∃ t : ℕ, step^[t] (2 * (162 * 68 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22354 = 23874) (by decide : step^[15] 23874 = 265)) (by decide : step^[15] 265 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_69 : ∃ t : ℕ, step^[t] (2 * (162 * 69 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22678 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_70 : ∃ t : ℕ, step^[t] (2 * (162 * 70 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23002 = 2050) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_71 : ∃ t : ℕ, step^[t] (2 * (162 * 71 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23326 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_72 : ∃ t : ℕ, step^[t] (2 * (162 * 72 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23650 = 25270) (by decide : step^[15] 25270 = 1124)) (by decide : step^[15] 1124 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_73 : ∃ t : ℕ, step^[t] (2 * (162 * 73 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23974 = 2134) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_74 : ∃ t : ℕ, step^[t] (2 * (162 * 74 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 24298 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_75 : ∃ t : ℕ, step^[t] (2 * (162 * 75 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24622 = 2194) (by decide : step^[15] 2194 = 195)) (by decide : step^[15] 195 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_76 : ∃ t : ℕ, step^[t] (2 * (162 * 76 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24946 = 6662) (by decide : step^[15] 6662 = 7126)) (by decide : step^[15] 7126 = 7613)) (by decide : step^[15] 7613 = 4065)) (by decide : step^[15] 4065 = 4343)) (by decide : step^[15] 4343 = 111334)) (by decide : step^[15] 111334 = 9908)) (by decide : step^[15] 9908 = 21166)) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_77 : ∃ t : ℕ, step^[t] (2 * (162 * 77 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 25270 = 1124) (by decide : step^[15] 1124 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_78 : ∃ t : ℕ, step^[t] (2 * (162 * 78 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25594 = 54674) (by decide : step^[15] 54674 = 2434)) (by decide : step^[15] 2434 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_79 : ∃ t : ℕ, step^[t] (2 * (162 * 79 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25918 = 55358) (by decide : step^[15] 55358 = 59117)) (by decide : step^[15] 59117 = 2630)) (by decide : step^[15] 2630 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_80 : ∃ t : ℕ, step^[t] (2 * (162 * 80 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 26242 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_81 : ∃ t : ℕ, step^[t] (2 * (162 * 81 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 26566 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_82 : ∃ t : ℕ, step^[t] (2 * (162 * 82 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 26890 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_83 : ∃ t : ℕ, step^[t] (2 * (162 * 83 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27214 = 2422) (by decide : step^[15] 2422 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_84 : ∃ t : ℕ, step^[t] (2 * (162 * 84 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 27538 = 306) (by decide : step^[15] 306 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_85 : ∃ t : ℕ, step^[t] (2 * (162 * 85 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 27862 = 7439) (by decide : step^[15] 7439 = 3972)) (by decide : step^[15] 3972 = 2121)) (by decide : step^[15] 2121 = 9070)) (by decide : step^[15] 9070 = 807)) (by decide : step^[15] 807 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_86 : ∃ t : ℕ, step^[t] (2 * (162 * 86 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28186 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_87 : ∃ t : ℕ, step^[t] (2 * (162 * 87 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28510 = 2537) (by decide : step^[15] 2537 = 5422)) (by decide : step^[15] 5422 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_88 : ∃ t : ℕ, step^[t] (2 * (162 * 88 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 28834 = 1283) (by decide : step^[15] 1283 = 686)) (by decide : step^[15] 686 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_89 : ∃ t : ℕ, step^[t] (2 * (162 * 89 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29158 = 1297) (by decide : step^[15] 1297 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_90 : ∃ t : ℕ, step^[t] (2 * (162 * 90 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29482 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_91 : ∃ t : ℕ, step^[t] (2 * (162 * 91 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 29806 = 127330) (by decide : step^[15] 127330 = 1416)) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_92 : ∃ t : ℕ, step^[t] (2 * (162 * 92 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 30130 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_93 : ∃ t : ℕ, step^[t] (2 * (162 * 93 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30454 = 16262) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_94 : ∃ t : ℕ, step^[t] (2 * (162 * 94 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 30778 = 1370) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_95 : ∃ t : ℕ, step^[t] (2 * (162 * 95 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31102 = 66430) (by decide : step^[15] 66430 = 141881)) (by decide : step^[15] 141881 = 37878)) (by decide : step^[15] 37878 = 1685)) (by decide : step^[15] 1685 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_96 : ∃ t : ℕ, step^[t] (2 * (162 * 96 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31426 = 349) (by decide : step^[15] 349 = 374)) (by decide : step^[15] 374 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_97 : ∃ t : ℕ, step^[t] (2 * (162 * 97 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 31750 = 29) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_98 : ∃ t : ℕ, step^[t] (2 * (162 * 98 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32074 = 34262) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_99 : ∃ t : ℕ, step^[t] (2 * (162 * 99 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32398 = 1441) (by decide : step^[15] 1441 = 386)) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_100 : ∃ t : ℕ, step^[t] (2 * (162 * 100 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32722 = 34946) (by decide : step^[15] 34946 = 778)) (by decide : step^[15] 778 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_101 : ∃ t : ℕ, step^[t] (2 * (162 * 101 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33046 = 1470) (by decide : step^[15] 1470 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_102 : ∃ t : ℕ, step^[t] (2 * (162 * 102 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33370 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_103 : ∃ t : ℕ, step^[t] (2 * (162 * 103 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33694 = 2998) (by decide : step^[15] 2998 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_104 : ∃ t : ℕ, step^[t] (2 * (162 * 104 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34018 = 31) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_105 : ∃ t : ℕ, step^[t] (2 * (162 * 105 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34342 = 3056) (by decide : step^[15] 3056 = 1632)) (by decide : step^[15] 1632 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_106 : ∃ t : ℕ, step^[t] (2 * (162 * 106 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34666 = 1546) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_107 : ∃ t : ℕ, step^[t] (2 * (162 * 107 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 34990 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_108 : ∃ t : ℕ, step^[t] (2 * (162 * 108 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35314 = 1571) (by decide : step^[15] 1571 = 839)) (by decide : step^[15] 839 = 897)) (by decide : step^[15] 897 = 240)) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_109 : ∃ t : ℕ, step^[t] (2 * (162 * 109 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35638 = 3171) (by decide : step^[15] 3171 = 1694)) (by decide : step^[15] 1694 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_110 : ∃ t : ℕ, step^[t] (2 * (162 * 110 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35962 = 3202) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_111 : ∃ t : ℕ, step^[t] (2 * (162 * 111 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36286 = 6458) (by decide : step^[15] 6458 = 575)) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_112 : ∃ t : ℕ, step^[t] (2 * (162 * 112 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 36610 = 203) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_113 : ∃ t : ℕ, step^[t] (2 * (162 * 113 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36934 = 1646) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_114 : ∃ t : ℕ, step^[t] (2 * (162 * 114 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37258 = 830) (by decide : step^[15] 830 = 888)) (by decide : step^[15] 888 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_115 : ∃ t : ℕ, step^[t] (2 * (162 * 115 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37582 = 80270) (by decide : step^[15] 80270 = 42862)) (by decide : step^[15] 42862 = 7630)) (by decide : step^[15] 7630 = 8150)) (by decide : step^[15] 8150 = 4353)) (by decide : step^[15] 4353 = 48)) (by decide : step^[15] 48 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_116 : ∃ t : ℕ, step^[t] (2 * (162 * 116 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37906 = 843) (by decide : step^[15] 843 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_117 : ∃ t : ℕ, step^[t] (2 * (162 * 117 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38230 = 212) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_118 : ∃ t : ℕ, step^[t] (2 * (162 * 118 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38554 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_119 : ∃ t : ℕ, step^[t] (2 * (162 * 119 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38878 = 83038) (by decide : step^[15] 83038 = 88676)) (by decide : step^[15] 88676 = 3946)) (by decide : step^[15] 3946 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_120 : ∃ t : ℕ, step^[t] (2 * (162 * 120 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39202 = 20938) (by decide : step^[15] 20938 = 2798)) (by decide : step^[15] 2798 = 249)) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_121 : ∃ t : ℕ, step^[t] (2 * (162 * 121 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39526 = 3518) (by decide : step^[15] 3518 = 626)) (by decide : step^[15] 626 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_122 : ∃ t : ℕ, step^[t] (2 * (162 * 122 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39850 = 296) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_123 : ∃ t : ℕ, step^[t] (2 * (162 * 123 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 40174 = 298) (by decide : step^[14] 298 = 2))⟩
private theorem exists_124 : ∃ t : ℕ, step^[t] (2 * (162 * 124 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40498 = 86506) (by decide : step^[15] 86506 = 7702)) (by decide : step^[15] 7702 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_125 : ∃ t : ℕ, step^[t] (2 * (162 * 125 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40822 = 3634) (by decide : step^[15] 3634 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_126 : ∃ t : ℕ, step^[t] (2 * (162 * 126 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41146 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_127 : ∃ t : ℕ, step^[t] (2 * (162 * 127 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41470 = 177146) (by decide : step^[15] 177146 = 378350)) (by decide : step^[15] 378350 = 202018)) (by decide : step^[15] 202018 = 4494)) (by decide : step^[15] 4494 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_128 : ∃ t : ℕ, step^[t] (2 * (162 * 128 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41794 = 11159) (by decide : step^[15] 11159 = 2979)) (by decide : step^[15] 2979 = 3182)) (by decide : step^[15] 3182 = 13606)) (by decide : step^[15] 13606 = 1211)) (by decide : step^[15] 1211 = 5182)) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_129 : ∃ t : ℕ, step^[t] (2 * (162 * 129 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 42118 = 938) (by decide : step^[13] 938 = 2))⟩
private theorem exists_130 : ∃ t : ℕ, step^[t] (2 * (162 * 130 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42442 = 1889) (by decide : step^[15] 1889 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_131 : ∃ t : ℕ, step^[t] (2 * (162 * 131 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42766 = 3806) (by decide : step^[15] 3806 = 8134)) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_132 : ∃ t : ℕ, step^[t] (2 * (162 * 132 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43090 = 46018) (by decide : step^[15] 46018 = 24574)) (by decide : step^[15] 24574 = 104975)) (by decide : step^[15] 104975 = 2690422)) (by decide : step^[15] 2690422 = 119709)) (by decide : step^[15] 119709 = 10654)) (by decide : step^[15] 10654 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_133 : ∃ t : ℕ, step^[t] (2 * (162 * 133 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43414 = 80) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_134 : ∃ t : ℕ, step^[t] (2 * (162 * 134 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43738 = 1946) (by decide : step^[15] 1946 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_135 : ∃ t : ℕ, step^[t] (2 * (162 * 135 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44062 = 3921) (by decide : step^[15] 3921 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_136 : ∃ t : ℕ, step^[t] (2 * (162 * 136 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44386 = 494) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_137 : ∃ t : ℕ, step^[t] (2 * (162 * 137 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44710 = 95498) (by decide : step^[15] 95498 = 1062)) (by decide : step^[15] 1062 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_138 : ∃ t : ℕ, step^[t] (2 * (162 * 138 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45034 = 8018) (by decide : step^[15] 8018 = 8565)) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_139 : ∃ t : ℕ, step^[t] (2 * (162 * 139 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45358 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_140 : ∃ t : ℕ, step^[t] (2 * (162 * 140 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45682 = 24394) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_141 : ∃ t : ℕ, step^[t] (2 * (162 * 141 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46006 = 4094) (by decide : step^[15] 4094 = 17495)) (by decide : step^[15] 17495 = 37367)) (by decide : step^[15] 37367 = 79808)) (by decide : step^[15] 79808 = 10653)) (by decide : step^[15] 10653 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_142 : ∃ t : ℕ, step^[t] (2 * (162 * 142 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46330 = 98962) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_143 : ∃ t : ℕ, step^[t] (2 * (162 * 143 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46654 = 99646) (by decide : step^[15] 99646 = 212822)) (by decide : step^[15] 212822 = 56818)) (by decide : step^[15] 56818 = 2528)) (by decide : step^[15] 2528 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_144 : ∃ t : ℕ, step^[t] (2 * (162 * 144 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 46978 = 25090) (by decide : step^[15] 25090 = 139)) (by decide : step^[15] 139 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_145 : ∃ t : ℕ, step^[t] (2 * (162 * 145 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47302 = 4211) (by decide : step^[15] 4211 = 4498)) (by decide : step^[15] 4498 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_146 : ∃ t : ℕ, step^[t] (2 * (162 * 146 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47626 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_147 : ∃ t : ℕ, step^[t] (2 * (162 * 147 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47950 = 2133) (by decide : step^[15] 2133 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_148 : ∃ t : ℕ, step^[t] (2 * (162 * 148 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48274 = 25778) (by decide : step^[15] 25778 = 27538)) (by decide : step^[15] 27538 = 306)) (by decide : step^[15] 306 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_149 : ∃ t : ℕ, step^[t] (2 * (162 * 149 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48598 = 2162) (by decide : step^[15] 2162 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_150 : ∃ t : ℕ, step^[t] (2 * (162 * 150 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48922 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_block_0_19 (i : ℕ) (hlo : 0 ≤ i) (hhi : i ≤ 19) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
  ∀ i : ℕ, i ≤ 150 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop :=
  ∀ i : ℕ, 150 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hhi
  exact exists_of_range i (Nat.zero_le i) hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1.H2 := by
  intro h1 h2 i
  rcases Nat.lt_or_ge 150 i with h | h
  · exact h2 i h
  · exact h1 i h

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1
