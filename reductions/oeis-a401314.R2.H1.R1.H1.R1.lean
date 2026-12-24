import OMAReductions.R_oeis_a401314_R2_H1_R1
import Mathlib

/-
  Explicit iteration counts for 0 ≤ i ≤ 150 of H1 of oeis-a401314.R2.H1.R1.
  The leftover is the same statement for i > 150.
-/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_0 : ∃ t : ℕ, step^[t] (2 * (9 * 0 + 7)) = 2 :=
  ⟨10, by decide⟩
private theorem exists_1 : ∃ t : ℕ, step^[t] (2 * (9 * 1 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 32 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_2 : ∃ t : ℕ, step^[t] (2 * (9 * 2 + 7)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_3 : ∃ t : ℕ, step^[t] (2 * (9 * 3 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 68 = 890) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_4 : ∃ t : ℕ, step^[t] (2 * (9 * 4 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 86 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_5 : ∃ t : ℕ, step^[t] (2 * (9 * 5 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 104 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_6 : ∃ t : ℕ, step^[t] (2 * (9 * 6 + 7)) = 2 :=
  ⟨12, by decide⟩
private theorem exists_7 : ∃ t : ℕ, step^[t] (2 * (9 * 7 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 140 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_8 : ∃ t : ℕ, step^[t] (2 * (9 * 8 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 158 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_9 : ∃ t : ℕ, step^[t] (2 * (9 * 9 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 176 = 47) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_10 : ∃ t : ℕ, step^[t] (2 * (9 * 10 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 194 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_11 : ∃ t : ℕ, step^[t] (2 * (9 * 11 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 212 = 455) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_12 : ∃ t : ℕ, step^[t] (2 * (9 * 12 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 230 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_13 : ∃ t : ℕ, step^[t] (2 * (9 * 13 + 7)) = 2 :=
  ⟨12, by decide⟩
private theorem exists_14 : ∃ t : ℕ, step^[t] (2 * (9 * 14 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 266 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_15 : ∃ t : ℕ, step^[t] (2 * (9 * 15 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 284 = 1834) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_16 : ∃ t : ℕ, step^[t] (2 * (9 * 16 + 7)) = 2 :=
  ⟨8, by decide⟩
private theorem exists_17 : ∃ t : ℕ, step^[t] (2 * (9 * 17 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 320 = 86) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_18 : ∃ t : ℕ, step^[t] (2 * (9 * 18 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 338 = 728) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_19 : ∃ t : ℕ, step^[t] (2 * (9 * 19 + 7)) = 2 :=
  ⟨14, by decide⟩
private theorem exists_20 : ∃ t : ℕ, step^[t] (2 * (9 * 20 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 374 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_21 : ∃ t : ℕ, step^[t] (2 * (9 * 21 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 392 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_22 : ∃ t : ℕ, step^[t] (2 * (9 * 22 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 410 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_23 : ∃ t : ℕ, step^[t] (2 * (9 * 23 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 428 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_24 : ∃ t : ℕ, step^[t] (2 * (9 * 24 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 446 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_25 : ∃ t : ℕ, step^[t] (2 * (9 * 25 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 464 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_26 : ∃ t : ℕ, step^[t] (2 * (9 * 26 + 7)) = 2 :=
  ⟨12, by decide⟩
private theorem exists_27 : ∃ t : ℕ, step^[t] (2 * (9 * 27 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 500 = 12850) (by decide : step^[15] 12850 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_28 : ∃ t : ℕ, step^[t] (2 * (9 * 28 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 518 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_29 : ∃ t : ℕ, step^[t] (2 * (9 * 29 + 7)) = 2 :=
  ⟨12, by decide⟩
private theorem exists_30 : ∃ t : ℕ, step^[t] (2 * (9 * 30 + 7)) = 2 :=
  ⟨8, by decide⟩
private theorem exists_31 : ∃ t : ℕ, step^[t] (2 * (9 * 31 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 572 = 1838) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_32 : ∃ t : ℕ, step^[t] (2 * (9 * 32 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 590 = 634) (by decide : step^[15] 634 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_33 : ∃ t : ℕ, step^[t] (2 * (9 * 33 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 608 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_34 : ∃ t : ℕ, step^[t] (2 * (9 * 34 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 626 = 168) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_35 : ∃ t : ℕ, step^[t] (2 * (9 * 35 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 644 = 4138) (by decide : step^[15] 4138 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_36 : ∃ t : ℕ, step^[t] (2 * (9 * 36 + 7)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_37 : ∃ t : ℕ, step^[t] (2 * (9 * 37 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 680 = 1457) (by decide : step^[15] 1457 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_38 : ∃ t : ℕ, step^[t] (2 * (9 * 38 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 698 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_39 : ∃ t : ℕ, step^[t] (2 * (9 * 39 + 7)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_40 : ∃ t : ℕ, step^[t] (2 * (9 * 40 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 734 = 65) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_41 : ∃ t : ℕ, step^[t] (2 * (9 * 41 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 752 = 402) (by decide : step^[10] 402 = 2))⟩
private theorem exists_42 : ∃ t : ℕ, step^[t] (2 * (9 * 42 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 770 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_43 : ∃ t : ℕ, step^[t] (2 * (9 * 43 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 788 = 20230) (by decide : step^[15] 20230 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_44 : ∃ t : ℕ, step^[t] (2 * (9 * 44 + 7)) = 2 :=
  ⟨11, by decide⟩
private theorem exists_45 : ∃ t : ℕ, step^[t] (2 * (9 * 45 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 824 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_46 : ∃ t : ℕ, step^[t] (2 * (9 * 46 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 842 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_47 : ∃ t : ℕ, step^[t] (2 * (9 * 47 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 860 = 230) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_48 : ∃ t : ℕ, step^[t] (2 * (9 * 48 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 878 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_49 : ∃ t : ℕ, step^[t] (2 * (9 * 49 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 896 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_50 : ∃ t : ℕ, step^[t] (2 * (9 * 50 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 914 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_51 : ∃ t : ℕ, step^[t] (2 * (9 * 51 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 932 = 998) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_52 : ∃ t : ℕ, step^[t] (2 * (9 * 52 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 950 = 42) (by decide : step^[2] 42 = 2))⟩
private theorem exists_53 : ∃ t : ℕ, step^[t] (2 * (9 * 53 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 968 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_54 : ∃ t : ℕ, step^[t] (2 * (9 * 54 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 986 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_55 : ∃ t : ℕ, step^[t] (2 * (9 * 55 + 7)) = 2 :=
  ⟨13, by decide⟩
private theorem exists_56 : ∃ t : ℕ, step^[t] (2 * (9 * 56 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1022 = 4373) (by decide : step^[15] 4373 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_57 : ∃ t : ℕ, step^[t] (2 * (9 * 57 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1040 = 1114) (by decide : step^[15] 1114 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_58 : ∃ t : ℕ, step^[t] (2 * (9 * 58 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1058 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_59 : ∃ t : ℕ, step^[t] (2 * (9 * 59 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 1076 = 2302) (by decide : step^[15] 2302 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_60 : ∃ t : ℕ, step^[t] (2 * (9 * 60 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1094 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_61 : ∃ t : ℕ, step^[t] (2 * (9 * 61 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1112 = 149) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_62 : ∃ t : ℕ, step^[t] (2 * (9 * 62 + 7)) = 2 :=
  ⟨9, by decide⟩
private theorem exists_63 : ∃ t : ℕ, step^[t] (2 * (9 * 63 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1148 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_64 : ∃ t : ℕ, step^[t] (2 * (9 * 64 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1166 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_65 : ∃ t : ℕ, step^[t] (2 * (9 * 65 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1184 = 53) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_66 : ∃ t : ℕ, step^[t] (2 * (9 * 66 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1202 = 1294) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_67 : ∃ t : ℕ, step^[t] (2 * (9 * 67 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 1220 = 1304) (by decide : step^[15] 1304 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_68 : ∃ t : ℕ, step^[t] (2 * (9 * 68 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1238 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_69 : ∃ t : ℕ, step^[t] (2 * (9 * 69 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1256 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_70 : ∃ t : ℕ, step^[t] (2 * (9 * 70 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1274 = 2734) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_71 : ∃ t : ℕ, step^[t] (2 * (9 * 71 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1292 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_72 : ∃ t : ℕ, step^[t] (2 * (9 * 72 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1310 = 2806) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_73 : ∃ t : ℕ, step^[t] (2 * (9 * 73 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1328 = 710) (by decide : step^[15] 710 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_74 : ∃ t : ℕ, step^[t] (2 * (9 * 74 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1346 = 180) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_75 : ∃ t : ℕ, step^[t] (2 * (9 * 75 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1364 = 69982) (by decide : step^[15] 69982 = 149470)) (by decide : step^[15] 149470 = 319234)) (by decide : step^[15] 319234 = 42614)) (by decide : step^[15] 42614 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_76 : ∃ t : ℕ, step^[t] (2 * (9 * 76 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1382 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_77 : ∃ t : ℕ, step^[t] (2 * (9 * 77 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1400 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_78 : ∃ t : ℕ, step^[t] (2 * (9 * 78 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1418 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_79 : ∃ t : ℕ, step^[t] (2 * (9 * 79 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1436 = 9214) (by decide : step^[15] 9214 = 39365)) (by decide : step^[15] 39365 = 84077)) (by decide : step^[15] 84077 = 44892)) (by decide : step^[15] 44892 = 11985)) (by decide : step^[15] 11985 = 533)) (by decide : step^[15] 533 = 143)) (by decide : step^[15] 143 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_80 : ∃ t : ℕ, step^[t] (2 * (9 * 80 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1454 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_81 : ∃ t : ℕ, step^[t] (2 * (9 * 81 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 1472 = 393) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_82 : ∃ t : ℕ, step^[t] (2 * (9 * 82 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1490 = 797) (by decide : step^[15] 797 = 213)) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_83 : ∃ t : ℕ, step^[t] (2 * (9 * 83 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1508 = 806) (by decide : step^[11] 806 = 2))⟩
private theorem exists_84 : ∃ t : ℕ, step^[t] (2 * (9 * 84 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1526 = 816) (by decide : step^[15] 816 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_85 : ∃ t : ℕ, step^[t] (2 * (9 * 85 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1544 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_86 : ∃ t : ℕ, step^[t] (2 * (9 * 86 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1562 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_87 : ∃ t : ℕ, step^[t] (2 * (9 * 87 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1580 = 845) (by decide : step^[15] 845 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_88 : ∃ t : ℕ, step^[t] (2 * (9 * 88 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 1598 = 3418) (by decide : step^[15] 3418 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_89 : ∃ t : ℕ, step^[t] (2 * (9 * 89 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1616 = 20734) (by decide : step^[15] 20734 = 44286)) (by decide : step^[15] 44286 = 94587)) (by decide : step^[15] 94587 = 50504)) (by decide : step^[15] 50504 = 1123)) (by decide : step^[15] 1123 = 600)) (by decide : step^[15] 600 = 323)) (by decide : step^[15] 323 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_90 : ∃ t : ℕ, step^[t] (2 * (9 * 90 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1634 = 18) (by decide : step^[12] 18 = 2))⟩
private theorem exists_91 : ∃ t : ℕ, step^[t] (2 * (9 * 91 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1652 = 441) (by decide : step^[15] 441 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_92 : ∃ t : ℕ, step^[t] (2 * (9 * 92 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1670 = 898) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_93 : ∃ t : ℕ, step^[t] (2 * (9 * 93 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1688 = 37) (by decide : step^[6] 37 = 2))⟩
private theorem exists_94 : ∃ t : ℕ, step^[t] (2 * (9 * 94 + 7)) = 2 :=
  ⟨7, by decide⟩
private theorem exists_95 : ∃ t : ℕ, step^[t] (2 * (9 * 95 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1724 = 1842) (by decide : step^[15] 1842 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_96 : ∃ t : ℕ, step^[t] (2 * (9 * 96 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1742 = 3725) (by decide : step^[15] 3725 = 95498)) (by decide : step^[15] 95498 = 1062)) (by decide : step^[15] 1062 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_97 : ∃ t : ℕ, step^[t] (2 * (9 * 97 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1760 = 941) (by decide : step^[15] 941 = 6038)) (by decide : step^[15] 6038 = 269)) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_98 : ∃ t : ℕ, step^[t] (2 * (9 * 98 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1778 = 951) (by decide : step^[15] 951 = 2033)) (by decide : step^[15] 2033 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_99 : ∃ t : ℕ, step^[t] (2 * (9 * 99 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1796 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_100 : ∃ t : ℕ, step^[t] (2 * (9 * 100 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1814 = 3886) (by decide : step^[15] 3886 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_101 : ∃ t : ℕ, step^[t] (2 * (9 * 101 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1832 = 81) (by decide : step^[14] 81 = 2))⟩
private theorem exists_102 : ∃ t : ℕ, step^[t] (2 * (9 * 102 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1850 = 82) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_103 : ∃ t : ℕ, step^[t] (2 * (9 * 103 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1868 = 1997) (by decide : step^[15] 1997 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_104 : ∃ t : ℕ, step^[t] (2 * (9 * 104 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1886 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_105 : ∃ t : ℕ, step^[t] (2 * (9 * 105 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1904 = 1017) (by decide : step^[15] 1017 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_106 : ∃ t : ℕ, step^[t] (2 * (9 * 106 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1922 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_107 : ∃ t : ℕ, step^[t] (2 * (9 * 107 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1940 = 2074) (by decide : step^[15] 2074 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_108 : ∃ t : ℕ, step^[t] (2 * (9 * 108 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1958 = 174) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_109 : ∃ t : ℕ, step^[t] (2 * (9 * 109 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1976 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_110 : ∃ t : ℕ, step^[t] (2 * (9 * 110 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1994 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_111 : ∃ t : ℕ, step^[t] (2 * (9 * 111 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2012 = 1078) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_112 : ∃ t : ℕ, step^[t] (2 * (9 * 112 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2030 = 90) (by decide : step^[9] 90 = 2))⟩
private theorem exists_113 : ∃ t : ℕ, step^[t] (2 * (9 * 113 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2048 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_114 : ∃ t : ℕ, step^[t] (2 * (9 * 114 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2066 = 1106) (by decide : step^[15] 1106 = 1184)) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_115 : ∃ t : ℕ, step^[t] (2 * (9 * 115 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2084 = 4454) (by decide : step^[15] 4454 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_116 : ∃ t : ℕ, step^[t] (2 * (9 * 116 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2102 = 2247) (by decide : step^[15] 2247 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_117 : ∃ t : ℕ, step^[t] (2 * (9 * 117 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2120 = 2267) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_118 : ∃ t : ℕ, step^[t] (2 * (9 * 118 + 7)) = 2 :=
  ⟨13, by decide⟩
private theorem exists_119 : ∃ t : ℕ, step^[t] (2 * (9 * 119 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2156 = 1154) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_120 : ∃ t : ℕ, step^[t] (2 * (9 * 120 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2174 = 193) (by decide : step^[15] 193 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_121 : ∃ t : ℕ, step^[t] (2 * (9 * 121 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2192 = 1174) (by decide : step^[15] 1174 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_122 : ∃ t : ℕ, step^[t] (2 * (9 * 122 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2210 = 197) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_123 : ∃ t : ℕ, step^[t] (2 * (9 * 123 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2228 = 49) (by decide : step^[15] 49 = 2))⟩
private theorem exists_124 : ∃ t : ℕ, step^[t] (2 * (9 * 124 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2246 = 202) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_125 : ∃ t : ℕ, step^[t] (2 * (9 * 125 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2264 = 1214) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_126 : ∃ t : ℕ, step^[t] (2 * (9 * 126 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2282 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_127 : ∃ t : ℕ, step^[t] (2 * (9 * 127 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2300 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_128 : ∃ t : ℕ, step^[t] (2 * (9 * 128 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2318 = 2482) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_129 : ∃ t : ℕ, step^[t] (2 * (9 * 129 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2336 = 314) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_130 : ∃ t : ℕ, step^[t] (2 * (9 * 130 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2354 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_131 : ∃ t : ℕ, step^[t] (2 * (9 * 131 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2372 = 2534) (by decide : step^[15] 2534 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_132 : ∃ t : ℕ, step^[t] (2 * (9 * 132 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2390 = 53) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_133 : ∃ t : ℕ, step^[t] (2 * (9 * 133 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2408 = 107) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_134 : ∃ t : ℕ, step^[t] (2 * (9 * 134 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2426 = 650) (by decide : step^[15] 650 = 2))⟩
private theorem exists_135 : ∃ t : ℕ, step^[t] (2 * (9 * 135 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2444 = 217) (by decide : step^[15] 217 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_136 : ∃ t : ℕ, step^[t] (2 * (9 * 136 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2462 = 438) (by decide : step^[15] 438 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_137 : ∃ t : ℕ, step^[t] (2 * (9 * 137 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2480 = 15902) (by decide : step^[15] 15902 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_138 : ∃ t : ℕ, step^[t] (2 * (9 * 138 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2498 = 2672) (by decide : step^[15] 2672 = 34262)) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_139 : ∃ t : ℕ, step^[t] (2 * (9 * 139 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2516 = 32258) (by decide : step^[15] 32258 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_140 : ∃ t : ℕ, step^[t] (2 * (9 * 140 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2534 = 226) (by decide : step^[5] 226 = 2))⟩
private theorem exists_141 : ∃ t : ℕ, step^[t] (2 * (9 * 141 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2552 = 2734) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_142 : ∃ t : ℕ, step^[t] (2 * (9 * 142 + 7)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_143 : ∃ t : ℕ, step^[t] (2 * (9 * 143 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2588 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_144 : ∃ t : ℕ, step^[t] (2 * (9 * 144 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2606 = 466) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_145 : ∃ t : ℕ, step^[t] (2 * (9 * 145 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2624 = 8414) (by decide : step^[15] 8414 = 8987)) (by decide : step^[15] 8987 = 38393)) (by decide : step^[15] 38393 = 41002)) (by decide : step^[15] 41002 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_146 : ∃ t : ℕ, step^[t] (2 * (9 * 146 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2642 = 5650) (by decide : step^[15] 5650 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_147 : ∃ t : ℕ, step^[t] (2 * (9 * 147 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2660 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_148 : ∃ t : ℕ, step^[t] (2 * (9 * 148 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2678 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_149 : ∃ t : ℕ, step^[t] (2 * (9 * 149 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2696 = 722) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_150 : ∃ t : ℕ, step^[t] (2 * (9 * 150 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2714 = 485) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_block_0_19 (i : ℕ) (hlo : 0 ≤ i) (hhi : i ≤ 19) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
  ∀ i : ℕ, i ≤ 150 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop :=
  ∀ i : ℕ, 150 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hhi
  exact exists_of_range i (Nat.zero_le i) hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1.H1 := by
  intro h1 h2 i
  rcases Nat.lt_or_ge 150 i with h | h
  · exact h2 i h
  · exact h1 i h

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1
