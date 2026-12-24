import OMAReductions.R_oeis_a401314_R2_H2_R1
import Mathlib

/-
  Explicit iteration counts for 0 ≤ i ≤ 150 of H1 of oeis-a401314.R2.H2.R1.
  The leftover is the same statement for i > 150.
-/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_0 : ∃ t : ℕ, step^[t] (2 * (27 * 0 + 13)) = 2 :=
  ⟨4, by decide⟩
private theorem exists_1 : ∃ t : ℕ, step^[t] (2 * (27 * 1 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 80 = 526) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_2 : ∃ t : ℕ, step^[t] (2 * (27 * 2 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 134 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_3 : ∃ t : ℕ, step^[t] (2 * (27 * 3 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 188 = 4858) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_4 : ∃ t : ℕ, step^[t] (2 * (27 * 4 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 242 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_5 : ∃ t : ℕ, step^[t] (2 * (27 * 5 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 296 = 159) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_6 : ∃ t : ℕ, step^[t] (2 * (27 * 6 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 350 = 754) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_7 : ∃ t : ℕ, step^[t] (2 * (27 * 7 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 404 = 216) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_8 : ∃ t : ℕ, step^[t] (2 * (27 * 8 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 458 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_9 : ∃ t : ℕ, step^[t] (2 * (27 * 9 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 512 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_10 : ∃ t : ℕ, step^[t] (2 * (27 * 10 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 566 = 1214) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_11 : ∃ t : ℕ, step^[t] (2 * (27 * 11 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 620 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_12 : ∃ t : ℕ, step^[t] (2 * (27 * 12 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 674 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_13 : ∃ t : ℕ, step^[t] (2 * (27 * 13 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 728 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_14 : ∃ t : ℕ, step^[t] (2 * (27 * 14 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 782 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_15 : ∃ t : ℕ, step^[t] (2 * (27 * 15 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 836 = 5366) (by decide : step^[15] 5366 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_16 : ∃ t : ℕ, step^[t] (2 * (27 * 16 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 890 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_17 : ∃ t : ℕ, step^[t] (2 * (27 * 17 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 944 = 252) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_18 : ∃ t : ℕ, step^[t] (2 * (27 * 18 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 998 = 89) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_19 : ∃ t : ℕ, step^[t] (2 * (27 * 19 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1052 = 23) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_20 : ∃ t : ℕ, step^[t] (2 * (27 * 20 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1106 = 1184) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_21 : ∃ t : ℕ, step^[t] (2 * (27 * 21 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1160 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_22 : ∃ t : ℕ, step^[t] (2 * (27 * 22 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1214 = 650) (by decide : step^[15] 650 = 2))⟩
private theorem exists_23 : ∃ t : ℕ, step^[t] (2 * (27 * 23 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1268 = 1355) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_24 : ∃ t : ℕ, step^[t] (2 * (27 * 24 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1322 = 60) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_25 : ∃ t : ℕ, step^[t] (2 * (27 * 25 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1376 = 15) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_26 : ∃ t : ℕ, step^[t] (2 * (27 * 26 + 13)) = 2 :=
  ⟨15, by decide⟩
private theorem exists_27 : ∃ t : ℕ, step^[t] (2 * (27 * 27 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1484 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_28 : ∃ t : ℕ, step^[t] (2 * (27 * 28 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1538 = 17) (by decide : step^[6] 17 = 2))⟩
private theorem exists_29 : ∃ t : ℕ, step^[t] (2 * (27 * 29 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1592 = 1) (by decide : step^[2] 1 = 2))⟩
private theorem exists_30 : ∃ t : ℕ, step^[t] (2 * (27 * 30 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1646 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_31 : ∃ t : ℕ, step^[t] (2 * (27 * 31 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1700 = 1817) (by decide : step^[15] 1817 = 7774)) (by decide : step^[15] 7774 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_32 : ∃ t : ℕ, step^[t] (2 * (27 * 32 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1754 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_33 : ∃ t : ℕ, step^[t] (2 * (27 * 33 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1808 = 483) (by decide : step^[15] 483 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_34 : ∃ t : ℕ, step^[t] (2 * (27 * 34 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 1862 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_35 : ∃ t : ℕ, step^[t] (2 * (27 * 35 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 1916 = 2050) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_36 : ∃ t : ℕ, step^[t] (2 * (27 * 36 + 13)) = 2 :=
  ⟨13, by decide⟩
private theorem exists_37 : ∃ t : ℕ, step^[t] (2 * (27 * 37 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2024 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_38 : ∃ t : ℕ, step^[t] (2 * (27 * 38 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2078 = 185) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_39 : ∃ t : ℕ, step^[t] (2 * (27 * 39 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2132 = 54674) (by decide : step^[15] 54674 = 2434)) (by decide : step^[15] 2434 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_40 : ∃ t : ℕ, step^[t] (2 * (27 * 40 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2186 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_41 : ∃ t : ℕ, step^[t] (2 * (27 * 41 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2240 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_42 : ∃ t : ℕ, step^[t] (2 * (27 * 42 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2294 = 614) (by decide : step^[15] 614 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_43 : ∃ t : ℕ, step^[t] (2 * (27 * 43 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2348 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_44 : ∃ t : ℕ, step^[t] (2 * (27 * 44 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2402 = 1294) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_45 : ∃ t : ℕ, step^[t] (2 * (27 * 45 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2456 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_46 : ∃ t : ℕ, step^[t] (2 * (27 * 46 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2510 = 1341) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_47 : ∃ t : ℕ, step^[t] (2 * (27 * 47 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2564 = 1370) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_48 : ∃ t : ℕ, step^[t] (2 * (27 * 48 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2618 = 2806) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_49 : ∃ t : ℕ, step^[t] (2 * (27 * 49 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2672 = 34262) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_50 : ∃ t : ℕ, step^[t] (2 * (27 * 50 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2726 = 11662) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_51 : ∃ t : ℕ, step^[t] (2 * (27 * 51 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2780 = 62) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_52 : ∃ t : ℕ, step^[t] (2 * (27 * 52 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2834 = 758) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_53 : ∃ t : ℕ, step^[t] (2 * (27 * 53 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2888 = 1546) (by decide : step^[15] 1546 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_54 : ∃ t : ℕ, step^[t] (2 * (27 * 54 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2942 = 6287) (by decide : step^[15] 6287 = 3357)) (by decide : step^[15] 3357 = 149)) (by decide : step^[15] 149 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_55 : ∃ t : ℕ, step^[t] (2 * (27 * 55 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2996 = 3202) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_56 : ∃ t : ℕ, step^[t] (2 * (27 * 56 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3050 = 274) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_57 : ∃ t : ℕ, step^[t] (2 * (27 * 57 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3104 = 830) (by decide : step^[15] 830 = 888)) (by decide : step^[15] 888 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_58 : ∃ t : ℕ, step^[t] (2 * (27 * 58 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3158 = 142) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_59 : ∃ t : ℕ, step^[t] (2 * (27 * 59 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3212 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_60 : ∃ t : ℕ, step^[t] (2 * (27 * 60 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3266 = 36) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_61 : ∃ t : ℕ, step^[t] (2 * (27 * 61 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3320 = 296) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_62 : ∃ t : ℕ, step^[t] (2 * (27 * 62 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3374 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_63 : ∃ t : ℕ, step^[t] (2 * (27 * 63 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3428 = 305) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_64 : ∃ t : ℕ, step^[t] (2 * (27 * 64 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 3482 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_65 : ∃ t : ℕ, step^[t] (2 * (27 * 65 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3536 = 1889) (by decide : step^[15] 1889 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_66 : ∃ t : ℕ, step^[t] (2 * (27 * 66 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3590 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_67 : ∃ t : ℕ, step^[t] (2 * (27 * 67 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3644 = 1946) (by decide : step^[15] 1946 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_68 : ∃ t : ℕ, step^[t] (2 * (27 * 68 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 3698 = 1978) (by decide : step^[15] 1978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_69 : ∃ t : ℕ, step^[t] (2 * (27 * 69 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3752 = 8018) (by decide : step^[15] 8018 = 8565)) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_70 : ∃ t : ℕ, step^[t] (2 * (27 * 70 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3806 = 8134) (by decide : step^[15] 8134 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_71 : ∃ t : ℕ, step^[t] (2 * (27 * 71 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3860 = 98962) (by decide : step^[15] 98962 = 4403)) (by decide : step^[15] 4403 = 9406)) (by decide : step^[15] 9406 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_72 : ∃ t : ℕ, step^[t] (2 * (27 * 72 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3914 = 174) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_73 : ∃ t : ℕ, step^[t] (2 * (27 * 73 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 3968 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_74 : ∃ t : ℕ, step^[t] (2 * (27 * 74 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4022 = 2150) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_75 : ∃ t : ℕ, step^[t] (2 * (27 * 75 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4076 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_76 : ∃ t : ℕ, step^[t] (2 * (27 * 76 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4130 = 94) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_77 : ∃ t : ℕ, step^[t] (2 * (27 * 77 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4184 = 46) (by decide : step^[9] 46 = 2))⟩
private theorem exists_78 : ∃ t : ℕ, step^[t] (2 * (27 * 78 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4238 = 2264) (by decide : step^[15] 2264 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_79 : ∃ t : ℕ, step^[t] (2 * (27 * 79 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4292 = 2292) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_80 : ∃ t : ℕ, step^[t] (2 * (27 * 80 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4346 = 193) (by decide : step^[15] 193 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_81 : ∃ t : ℕ, step^[t] (2 * (27 * 81 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4400 = 1175) (by decide : step^[15] 1175 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_82 : ∃ t : ℕ, step^[t] (2 * (27 * 82 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4454 = 99) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_83 : ∃ t : ℕ, step^[t] (2 * (27 * 83 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4508 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_84 : ∃ t : ℕ, step^[t] (2 * (27 * 84 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4562 = 2438) (by decide : step^[15] 2438 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_85 : ∃ t : ℕ, step^[t] (2 * (27 * 85 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4616 = 2470) (by decide : step^[15] 2470 = 440)) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_86 : ∃ t : ℕ, step^[t] (2 * (27 * 86 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4670 = 4990) (by decide : step^[15] 4990 = 10661)) (by decide : step^[15] 10661 = 474)) (by decide : step^[15] 474 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_87 : ∃ t : ℕ, step^[t] (2 * (27 * 87 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4724 = 1262) (by decide : step^[15] 1262 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_88 : ∃ t : ℕ, step^[t] (2 * (27 * 88 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 4778 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_89 : ∃ t : ℕ, step^[t] (2 * (27 * 89 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 4832 = 2582) (by decide : step^[15] 2582 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_90 : ∃ t : ℕ, step^[t] (2 * (27 * 90 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 4886 = 217) (by decide : step^[15] 217 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_91 : ∃ t : ℕ, step^[t] (2 * (27 * 91 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4940 = 5278) (by decide : step^[15] 5278 = 470)) (by decide : step^[15] 470 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_92 : ∃ t : ℕ, step^[t] (2 * (27 * 92 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4994 = 222) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_93 : ∃ t : ℕ, step^[t] (2 * (27 * 93 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5048 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_94 : ∃ t : ℕ, step^[t] (2 * (27 * 94 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5102 = 10906) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_95 : ∃ t : ℕ, step^[t] (2 * (27 * 95 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5156 = 11015) (by decide : step^[15] 11015 = 23530)) (by decide : step^[15] 23530 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_96 : ∃ t : ℕ, step^[t] (2 * (27 * 96 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5210 = 466) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_97 : ∃ t : ℕ, step^[t] (2 * (27 * 97 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5264 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_98 : ∃ t : ℕ, step^[t] (2 * (27 * 98 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5318 = 238) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_99 : ∃ t : ℕ, step^[t] (2 * (27 * 99 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5372 = 1434) (by decide : step^[15] 1434 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_100 : ∃ t : ℕ, step^[t] (2 * (27 * 100 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5426 = 2902) (by decide : step^[15] 2902 = 64)) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_101 : ∃ t : ℕ, step^[t] (2 * (27 * 101 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5480 = 122) (by decide : step^[12] 122 = 2))⟩
private theorem exists_102 : ∃ t : ℕ, step^[t] (2 * (27 * 102 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5534 = 23650) (by decide : step^[15] 23650 = 25270)) (by decide : step^[15] 25270 = 1124)) (by decide : step^[15] 1124 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_103 : ∃ t : ℕ, step^[t] (2 * (27 * 103 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5588 = 5968) (by decide : step^[15] 5968 = 1594)) (by decide : step^[15] 1594 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_104 : ∃ t : ℕ, step^[t] (2 * (27 * 104 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5642 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_105 : ∃ t : ℕ, step^[t] (2 * (27 * 105 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5696 = 760) (by decide : step^[15] 760 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_106 : ∃ t : ℕ, step^[t] (2 * (27 * 106 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5750 = 512) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_107 : ∃ t : ℕ, step^[t] (2 * (27 * 107 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5804 = 64) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_108 : ∃ t : ℕ, step^[t] (2 * (27 * 108 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5858 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_109 : ∃ t : ℕ, step^[t] (2 * (27 * 109 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5912 = 6317) (by decide : step^[15] 6317 = 3374)) (by decide : step^[15] 3374 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_110 : ∃ t : ℕ, step^[t] (2 * (27 * 110 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5966 = 1593) (by decide : step^[15] 1593 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_111 : ∃ t : ℕ, step^[t] (2 * (27 * 111 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6020 = 38582) (by decide : step^[15] 38582 = 20602)) (by decide : step^[15] 20602 = 3670)) (by decide : step^[15] 3670 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_112 : ∃ t : ℕ, step^[t] (2 * (27 * 112 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6074 = 135) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_113 : ∃ t : ℕ, step^[t] (2 * (27 * 113 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6128 = 78550) (by decide : step^[15] 78550 = 1747)) (by decide : step^[15] 1747 = 933)) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_114 : ∃ t : ℕ, step^[t] (2 * (27 * 114 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6182 = 275) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_115 : ∃ t : ℕ, step^[t] (2 * (27 * 115 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6236 = 1665) (by decide : step^[15] 1665 = 1781)) (by decide : step^[15] 1781 = 45682)) (by decide : step^[15] 45682 = 24394)) (by decide : step^[15] 24394 = 26062)) (by decide : step^[15] 26062 = 27833)) (by decide : step^[15] 27833 = 29726)) (by decide : step^[15] 29726 = 5291)) (by decide : step^[15] 5291 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_116 : ∃ t : ℕ, step^[t] (2 * (27 * 116 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6290 = 6722) (by decide : step^[15] 6722 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_117 : ∃ t : ℕ, step^[t] (2 * (27 * 117 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6344 = 141) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_118 : ∃ t : ℕ, step^[t] (2 * (27 * 118 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6398 = 13668) (by decide : step^[15] 13668 = 608)) (by decide : step^[15] 608 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_119 : ∃ t : ℕ, step^[t] (2 * (27 * 119 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6452 = 6891) (by decide : step^[15] 6891 = 14722)) (by decide : step^[15] 14722 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_120 : ∃ t : ℕ, step^[t] (2 * (27 * 120 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6506 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_121 : ∃ t : ℕ, step^[t] (2 * (27 * 121 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6560 = 74) (by decide : step^[13] 74 = 2))⟩
private theorem exists_122 : ∃ t : ℕ, step^[t] (2 * (27 * 122 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6614 = 3533) (by decide : step^[15] 3533 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_123 : ∃ t : ℕ, step^[t] (2 * (27 * 123 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6668 = 3561) (by decide : step^[15] 3561 = 3804)) (by decide : step^[15] 3804 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_124 : ∃ t : ℕ, step^[t] (2 * (27 * 124 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6722 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_125 : ∃ t : ℕ, step^[t] (2 * (27 * 125 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6776 = 75) (by decide : step^[7] 75 = 2))⟩
private theorem exists_126 : ∃ t : ℕ, step^[t] (2 * (27 * 126 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6830 = 1826) (by decide : step^[15] 1826 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_127 : ∃ t : ℕ, step^[t] (2 * (27 * 127 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6884 = 76) (by decide : step^[15] 76 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_128 : ∃ t : ℕ, step^[t] (2 * (27 * 128 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6938 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_129 : ∃ t : ℕ, step^[t] (2 * (27 * 129 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6992 = 3734) (by decide : step^[15] 3734 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_130 : ∃ t : ℕ, step^[t] (2 * (27 * 130 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7046 = 627) (by decide : step^[15] 627 = 8050)) (by decide : step^[15] 8050 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_131 : ∃ t : ℕ, step^[t] (2 * (27 * 131 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7100 = 7583) (by decide : step^[15] 7583 = 16197)) (by decide : step^[15] 16197 = 360)) (by decide : step^[15] 360 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_132 : ∃ t : ℕ, step^[t] (2 * (27 * 132 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7154 = 79) (by decide : step^[15] 79 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_133 : ∃ t : ℕ, step^[t] (2 * (27 * 133 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7208 = 7702) (by decide : step^[15] 7702 = 171)) (by decide : step^[15] 171 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_134 : ∃ t : ℕ, step^[t] (2 * (27 * 134 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7262 = 7757) (by decide : step^[15] 7757 = 99418)) (by decide : step^[15] 99418 = 4424)) (by decide : step^[15] 4424 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_135 : ∃ t : ℕ, step^[t] (2 * (27 * 135 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7316 = 7814) (by decide : step^[15] 7814 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_136 : ∃ t : ℕ, step^[t] (2 * (27 * 136 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7370 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_137 : ∃ t : ℕ, step^[t] (2 * (27 * 137 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7424 = 23794) (by decide : step^[15] 23794 = 25414)) (by decide : step^[15] 25414 = 1131)) (by decide : step^[15] 1131 = 1210)) (by decide : step^[9] 1210 = 2))⟩
private theorem exists_138 : ∃ t : ℕ, step^[t] (2 * (27 * 138 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7478 = 7988) (by decide : step^[15] 7988 = 17063)) (by decide : step^[15] 17063 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_139 : ∃ t : ℕ, step^[t] (2 * (27 * 139 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7532 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_140 : ∃ t : ℕ, step^[t] (2 * (27 * 140 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7586 = 84) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_141 : ∃ t : ℕ, step^[t] (2 * (27 * 141 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7640 = 170) (by decide : step^[3] 170 = 2))⟩
private theorem exists_142 : ∃ t : ℕ, step^[t] (2 * (27 * 142 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7694 = 342) (by decide : step^[15] 342 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_143 : ∃ t : ℕ, step^[t] (2 * (27 * 143 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7748 = 198610) (by decide : step^[15] 198610 = 212093)) (by decide : step^[15] 212093 = 5435746)) (by decide : step^[15] 5435746 = 60465)) (by decide : step^[15] 60465 = 5381)) (by decide : step^[15] 5381 = 5750)) (by decide : step^[15] 5750 = 512)) (by decide : step^[15] 512 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_144 : ∃ t : ℕ, step^[t] (2 * (27 * 144 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7802 = 1390) (by decide : step^[15] 1390 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_145 : ∃ t : ℕ, step^[t] (2 * (27 * 145 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7856 = 2098) (by decide : step^[15] 2098 = 93)) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_146 : ∃ t : ℕ, step^[t] (2 * (27 * 146 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7910 = 176) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_147 : ∃ t : ℕ, step^[t] (2 * (27 * 147 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7964 = 25522) (by decide : step^[15] 25522 = 284)) (by decide : step^[15] 284 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_148 : ∃ t : ℕ, step^[t] (2 * (27 * 148 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8018 = 8565) (by decide : step^[15] 8565 = 4574)) (by decide : step^[15] 4574 = 9773)) (by decide : step^[15] 9773 = 10437)) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_149 : ∃ t : ℕ, step^[t] (2 * (27 * 149 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8072 = 8626) (by decide : step^[15] 8626 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_150 : ∃ t : ℕ, step^[t] (2 * (27 * 150 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8126 = 1446) (by decide : step^[15] 1446 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_block_0_19 (i : ℕ) (hlo : 0 ≤ i) (hhi : i ≤ 19) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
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
  ∀ i : ℕ, i ≤ 150 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop :=
  ∀ i : ℕ, 150 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hhi
  exact exists_of_range i (Nat.zero_le i) hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1.H1 := by
  intro h1 h2 i
  rcases Nat.lt_or_ge 150 i with h | h
  · exact h2 i h
  · exact h1 i h

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1
