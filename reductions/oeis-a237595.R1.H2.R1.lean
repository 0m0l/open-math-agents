import OMAReductions.R_oeis_a237595_R1
import Mathlib

/-
  Every n with 2 ≤ n ≤ 181 satisfies the leftover claim H2 of oeis-a237595.R1, by explicit witnesses.
  The leftover is every n > 181.
-/

namespace OMA.R_oeis_a237595_R1_H2_R1

private theorem exists_2 (hp : ¬ Nat.Prime 2) :
    ∃ k, 2 ≤ k ∧ k ≤ 2 ∧ (2 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_3 (hp : ¬ Nat.Prime 3) :
    ∃ k, 2 ≤ k ∧ k ≤ 3 ∧ (3 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_4 (hp : ¬ Nat.Prime 4) :
    ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ (4 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_5 (hp : ¬ Nat.Prime 5) :
    ∃ k, 2 ≤ k ∧ k ≤ 5 ∧ (5 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_6 (hp : ¬ Nat.Prime 6) :
    ∃ k, 2 ≤ k ∧ k ≤ 6 ∧ (6 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_7 (hp : ¬ Nat.Prime 7) :
    ∃ k, 2 ≤ k ∧ k ≤ 7 ∧ (7 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_8 (hp : ¬ Nat.Prime 8) :
    ∃ k, 2 ≤ k ∧ k ≤ 8 ∧ (8 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_9 (hp : ¬ Nat.Prime 9) :
    ∃ k, 2 ≤ k ∧ k ≤ 9 ∧ (9 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_10 (hp : ¬ Nat.Prime 10) :
    ∃ k, 2 ≤ k ∧ k ≤ 10 ∧ (10 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_11 (hp : ¬ Nat.Prime 11) :
    ∃ k, 2 ≤ k ∧ k ≤ 11 ∧ (11 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_12 (hp : ¬ Nat.Prime 12) :
    ∃ k, 2 ≤ k ∧ k ≤ 12 ∧ (12 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_13 (hp : ¬ Nat.Prime 13) :
    ∃ k, 2 ≤ k ∧ k ≤ 13 ∧ (13 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_14 (hp : ¬ Nat.Prime 14) :
    ∃ k, 2 ≤ k ∧ k ≤ 14 ∧ (14 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_15 (hp : ¬ Nat.Prime 15) :
    ∃ k, 2 ≤ k ∧ k ≤ 15 ∧ (15 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_16 (hp : ¬ Nat.Prime 16) :
    ∃ k, 2 ≤ k ∧ k ≤ 16 ∧ (16 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_17 (hp : ¬ Nat.Prime 17) :
    ∃ k, 2 ≤ k ∧ k ≤ 17 ∧ (17 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_18 (hp : ¬ Nat.Prime 18) :
    ∃ k, 2 ≤ k ∧ k ≤ 18 ∧ (18 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_19 (hp : ¬ Nat.Prime 19) :
    ∃ k, 2 ≤ k ∧ k ≤ 19 ∧ (19 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_20 (hp : ¬ Nat.Prime 20) :
    ∃ k, 2 ≤ k ∧ k ≤ 20 ∧ (20 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_21 (hp : ¬ Nat.Prime 21) :
    ∃ k, 2 ≤ k ∧ k ≤ 21 ∧ (21 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_22 (hp : ¬ Nat.Prime 22) :
    ∃ k, 2 ≤ k ∧ k ≤ 22 ∧ (22 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_23 (hp : ¬ Nat.Prime 23) :
    ∃ k, 2 ≤ k ∧ k ≤ 23 ∧ (23 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_24 (hp : ¬ Nat.Prime 24) :
    ∃ k, 2 ≤ k ∧ k ≤ 24 ∧ (24 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_25 (hp : ¬ Nat.Prime 25) :
    ∃ k, 2 ≤ k ∧ k ≤ 25 ∧ (25 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_26 (hp : ¬ Nat.Prime 26) :
    ∃ k, 2 ≤ k ∧ k ≤ 26 ∧ (26 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_27 (hp : ¬ Nat.Prime 27) :
    ∃ k, 2 ≤ k ∧ k ≤ 27 ∧ (27 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_28 (hp : ¬ Nat.Prime 28) :
    ∃ k, 2 ≤ k ∧ k ≤ 28 ∧ (28 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_29 (hp : ¬ Nat.Prime 29) :
    ∃ k, 2 ≤ k ∧ k ≤ 29 ∧ (29 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_30 (hp : ¬ Nat.Prime 30) :
    ∃ k, 2 ≤ k ∧ k ≤ 30 ∧ (30 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_31 (hp : ¬ Nat.Prime 31) :
    ∃ k, 2 ≤ k ∧ k ≤ 31 ∧ (31 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_32 (hp : ¬ Nat.Prime 32) :
    ∃ k, 2 ≤ k ∧ k ≤ 32 ∧ (32 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_33 (hp : ¬ Nat.Prime 33) :
    ∃ k, 2 ≤ k ∧ k ≤ 33 ∧ (33 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_34 (hp : ¬ Nat.Prime 34) :
    ∃ k, 2 ≤ k ∧ k ≤ 34 ∧ (34 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_35 (hp : ¬ Nat.Prime 35) :
    ∃ k, 2 ≤ k ∧ k ≤ 35 ∧ (35 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_36 (hp : ¬ Nat.Prime 36) :
    ∃ k, 2 ≤ k ∧ k ≤ 36 ∧ (36 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_37 (hp : ¬ Nat.Prime 37) :
    ∃ k, 2 ≤ k ∧ k ≤ 37 ∧ (37 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_38 (hp : ¬ Nat.Prime 38) :
    ∃ k, 2 ≤ k ∧ k ≤ 38 ∧ (38 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_39 (hp : ¬ Nat.Prime 39) :
    ∃ k, 2 ≤ k ∧ k ≤ 39 ∧ (39 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_40 (hp : ¬ Nat.Prime 40) :
    ∃ k, 2 ≤ k ∧ k ≤ 40 ∧ (40 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_41 (hp : ¬ Nat.Prime 41) :
    ∃ k, 2 ≤ k ∧ k ≤ 41 ∧ (41 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_42 (hp : ¬ Nat.Prime 42) :
    ∃ k, 2 ≤ k ∧ k ≤ 42 ∧ (42 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_43 (hp : ¬ Nat.Prime 43) :
    ∃ k, 2 ≤ k ∧ k ≤ 43 ∧ (43 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_44 (hp : ¬ Nat.Prime 44) :
    ∃ k, 2 ≤ k ∧ k ≤ 44 ∧ (44 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_45 (hp : ¬ Nat.Prime 45) :
    ∃ k, 2 ≤ k ∧ k ≤ 45 ∧ (45 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_46 (hp : ¬ Nat.Prime 46) :
    ∃ k, 2 ≤ k ∧ k ≤ 46 ∧ (46 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_47 (hp : ¬ Nat.Prime 47) :
    ∃ k, 2 ≤ k ∧ k ≤ 47 ∧ (47 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_48 (hp : ¬ Nat.Prime 48) :
    ∃ k, 2 ≤ k ∧ k ≤ 48 ∧ (48 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_49 (hp : ¬ Nat.Prime 49) :
    ∃ k, 2 ≤ k ∧ k ≤ 49 ∧ (49 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_50 (hp : ¬ Nat.Prime 50) :
    ∃ k, 2 ≤ k ∧ k ≤ 50 ∧ (50 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_51 (hp : ¬ Nat.Prime 51) :
    ∃ k, 2 ≤ k ∧ k ≤ 51 ∧ (51 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_52 (hp : ¬ Nat.Prime 52) :
    ∃ k, 2 ≤ k ∧ k ≤ 52 ∧ (52 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_53 (hp : ¬ Nat.Prime 53) :
    ∃ k, 2 ≤ k ∧ k ≤ 53 ∧ (53 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_54 (hp : ¬ Nat.Prime 54) :
    ∃ k, 2 ≤ k ∧ k ≤ 54 ∧ (54 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_55 (hp : ¬ Nat.Prime 55) :
    ∃ k, 2 ≤ k ∧ k ≤ 55 ∧ (55 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_56 (hp : ¬ Nat.Prime 56) :
    ∃ k, 2 ≤ k ∧ k ≤ 56 ∧ (56 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_57 (hp : ¬ Nat.Prime 57) :
    ∃ k, 2 ≤ k ∧ k ≤ 57 ∧ (57 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_58 (hp : ¬ Nat.Prime 58) :
    ∃ k, 2 ≤ k ∧ k ≤ 58 ∧ (58 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_59 (hp : ¬ Nat.Prime 59) :
    ∃ k, 2 ≤ k ∧ k ≤ 59 ∧ (59 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_60 (hp : ¬ Nat.Prime 60) :
    ∃ k, 2 ≤ k ∧ k ≤ 60 ∧ (60 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_61 (hp : ¬ Nat.Prime 61) :
    ∃ k, 2 ≤ k ∧ k ≤ 61 ∧ (61 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_62 (hp : ¬ Nat.Prime 62) :
    ∃ k, 2 ≤ k ∧ k ≤ 62 ∧ (62 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_63 (hp : ¬ Nat.Prime 63) :
    ∃ k, 2 ≤ k ∧ k ≤ 63 ∧ (63 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_64 (hp : ¬ Nat.Prime 64) :
    ∃ k, 2 ≤ k ∧ k ≤ 64 ∧ (64 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_65 (hp : ¬ Nat.Prime 65) :
    ∃ k, 2 ≤ k ∧ k ≤ 65 ∧ (65 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_66 (hp : ¬ Nat.Prime 66) :
    ∃ k, 2 ≤ k ∧ k ≤ 66 ∧ (66 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_67 (hp : ¬ Nat.Prime 67) :
    ∃ k, 2 ≤ k ∧ k ≤ 67 ∧ (67 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_68 (hp : ¬ Nat.Prime 68) :
    ∃ k, 2 ≤ k ∧ k ≤ 68 ∧ (68 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_69 (hp : ¬ Nat.Prime 69) :
    ∃ k, 2 ≤ k ∧ k ≤ 69 ∧ (69 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_70 (hp : ¬ Nat.Prime 70) :
    ∃ k, 2 ≤ k ∧ k ≤ 70 ∧ (70 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_71 (hp : ¬ Nat.Prime 71) :
    ∃ k, 2 ≤ k ∧ k ≤ 71 ∧ (71 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_72 (hp : ¬ Nat.Prime 72) :
    ∃ k, 2 ≤ k ∧ k ≤ 72 ∧ (72 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_73 (hp : ¬ Nat.Prime 73) :
    ∃ k, 2 ≤ k ∧ k ≤ 73 ∧ (73 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_74 (hp : ¬ Nat.Prime 74) :
    ∃ k, 2 ≤ k ∧ k ≤ 74 ∧ (74 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_75 (hp : ¬ Nat.Prime 75) :
    ∃ k, 2 ≤ k ∧ k ≤ 75 ∧ (75 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_76 (hp : ¬ Nat.Prime 76) :
    ∃ k, 2 ≤ k ∧ k ≤ 76 ∧ (76 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_77 (hp : ¬ Nat.Prime 77) :
    ∃ k, 2 ≤ k ∧ k ≤ 77 ∧ (77 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨9, by norm_num, by norm_num, by rw [show Nat.primeCounting 72 = 20 by decide +kernel]; norm_num⟩
private theorem exists_78 (hp : ¬ Nat.Prime 78) :
    ∃ k, 2 ≤ k ∧ k ≤ 78 ∧ (78 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_79 (hp : ¬ Nat.Prime 79) :
    ∃ k, 2 ≤ k ∧ k ≤ 79 ∧ (79 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_80 (hp : ¬ Nat.Prime 80) :
    ∃ k, 2 ≤ k ∧ k ≤ 80 ∧ (80 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_81 (hp : ¬ Nat.Prime 81) :
    ∃ k, 2 ≤ k ∧ k ≤ 81 ∧ (81 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_82 (hp : ¬ Nat.Prime 82) :
    ∃ k, 2 ≤ k ∧ k ≤ 82 ∧ (82 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_83 (hp : ¬ Nat.Prime 83) :
    ∃ k, 2 ≤ k ∧ k ≤ 83 ∧ (83 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_84 (hp : ¬ Nat.Prime 84) :
    ∃ k, 2 ≤ k ∧ k ≤ 84 ∧ (84 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_85 (hp : ¬ Nat.Prime 85) :
    ∃ k, 2 ≤ k ∧ k ≤ 85 ∧ (85 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_86 (hp : ¬ Nat.Prime 86) :
    ∃ k, 2 ≤ k ∧ k ≤ 86 ∧ (86 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_87 (hp : ¬ Nat.Prime 87) :
    ∃ k, 2 ≤ k ∧ k ≤ 87 ∧ (87 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_88 (hp : ¬ Nat.Prime 88) :
    ∃ k, 2 ≤ k ∧ k ≤ 88 ∧ (88 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_89 (hp : ¬ Nat.Prime 89) :
    ∃ k, 2 ≤ k ∧ k ≤ 89 ∧ (89 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_90 (hp : ¬ Nat.Prime 90) :
    ∃ k, 2 ≤ k ∧ k ≤ 90 ∧ (90 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨7, by norm_num, by norm_num, by rw [show Nat.primeCounting 42 = 13 by decide +kernel]; norm_num⟩
private theorem exists_91 (hp : ¬ Nat.Prime 91) :
    ∃ k, 2 ≤ k ∧ k ≤ 91 ∧ (91 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_92 (hp : ¬ Nat.Prime 92) :
    ∃ k, 2 ≤ k ∧ k ≤ 92 ∧ (92 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_93 (hp : ¬ Nat.Prime 93) :
    ∃ k, 2 ≤ k ∧ k ≤ 93 ∧ (93 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_94 (hp : ¬ Nat.Prime 94) :
    ∃ k, 2 ≤ k ∧ k ≤ 94 ∧ (94 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_95 (hp : ¬ Nat.Prime 95) :
    ∃ k, 2 ≤ k ∧ k ≤ 95 ∧ (95 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_96 (hp : ¬ Nat.Prime 96) :
    ∃ k, 2 ≤ k ∧ k ≤ 96 ∧ (96 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_97 (hp : ¬ Nat.Prime 97) :
    ∃ k, 2 ≤ k ∧ k ≤ 97 ∧ (97 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_98 (hp : ¬ Nat.Prime 98) :
    ∃ k, 2 ≤ k ∧ k ≤ 98 ∧ (98 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_99 (hp : ¬ Nat.Prime 99) :
    ∃ k, 2 ≤ k ∧ k ≤ 99 ∧ (99 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_100 (hp : ¬ Nat.Prime 100) :
    ∃ k, 2 ≤ k ∧ k ≤ 100 ∧ (100 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_101 (hp : ¬ Nat.Prime 101) :
    ∃ k, 2 ≤ k ∧ k ≤ 101 ∧ (101 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_102 (hp : ¬ Nat.Prime 102) :
    ∃ k, 2 ≤ k ∧ k ≤ 102 ∧ (102 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_103 (hp : ¬ Nat.Prime 103) :
    ∃ k, 2 ≤ k ∧ k ≤ 103 ∧ (103 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_104 (hp : ¬ Nat.Prime 104) :
    ∃ k, 2 ≤ k ∧ k ≤ 104 ∧ (104 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_105 (hp : ¬ Nat.Prime 105) :
    ∃ k, 2 ≤ k ∧ k ≤ 105 ∧ (105 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_106 (hp : ¬ Nat.Prime 106) :
    ∃ k, 2 ≤ k ∧ k ≤ 106 ∧ (106 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_107 (hp : ¬ Nat.Prime 107) :
    ∃ k, 2 ≤ k ∧ k ≤ 107 ∧ (107 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_108 (hp : ¬ Nat.Prime 108) :
    ∃ k, 2 ≤ k ∧ k ≤ 108 ∧ (108 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_109 (hp : ¬ Nat.Prime 109) :
    ∃ k, 2 ≤ k ∧ k ≤ 109 ∧ (109 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_110 (hp : ¬ Nat.Prime 110) :
    ∃ k, 2 ≤ k ∧ k ≤ 110 ∧ (110 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_111 (hp : ¬ Nat.Prime 111) :
    ∃ k, 2 ≤ k ∧ k ≤ 111 ∧ (111 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_112 (hp : ¬ Nat.Prime 112) :
    ∃ k, 2 ≤ k ∧ k ≤ 112 ∧ (112 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_113 (hp : ¬ Nat.Prime 113) :
    ∃ k, 2 ≤ k ∧ k ≤ 113 ∧ (113 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_114 (hp : ¬ Nat.Prime 114) :
    ∃ k, 2 ≤ k ∧ k ≤ 114 ∧ (114 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨7, by norm_num, by norm_num, by rw [show Nat.primeCounting 42 = 13 by decide +kernel]; norm_num⟩
private theorem exists_115 (hp : ¬ Nat.Prime 115) :
    ∃ k, 2 ≤ k ∧ k ≤ 115 ∧ (115 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_116 (hp : ¬ Nat.Prime 116) :
    ∃ k, 2 ≤ k ∧ k ≤ 116 ∧ (116 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨20, by norm_num, by norm_num, by rw [show Nat.primeCounting 380 = 75 by decide +kernel]; norm_num⟩
private theorem exists_117 (hp : ¬ Nat.Prime 117) :
    ∃ k, 2 ≤ k ∧ k ≤ 117 ∧ (117 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_118 (hp : ¬ Nat.Prime 118) :
    ∃ k, 2 ≤ k ∧ k ≤ 118 ∧ (118 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨7, by norm_num, by norm_num, by rw [show Nat.primeCounting 42 = 13 by decide +kernel]; norm_num⟩
private theorem exists_119 (hp : ¬ Nat.Prime 119) :
    ∃ k, 2 ≤ k ∧ k ≤ 119 ∧ (119 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_120 (hp : ¬ Nat.Prime 120) :
    ∃ k, 2 ≤ k ∧ k ≤ 120 ∧ (120 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨11, by norm_num, by norm_num, by rw [show Nat.primeCounting 110 = 29 by decide +kernel]; norm_num⟩
private theorem exists_121 (hp : ¬ Nat.Prime 121) :
    ∃ k, 2 ≤ k ∧ k ≤ 121 ∧ (121 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_122 (hp : ¬ Nat.Prime 122) :
    ∃ k, 2 ≤ k ∧ k ≤ 122 ∧ (122 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_123 (hp : ¬ Nat.Prime 123) :
    ∃ k, 2 ≤ k ∧ k ≤ 123 ∧ (123 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_124 (hp : ¬ Nat.Prime 124) :
    ∃ k, 2 ≤ k ∧ k ≤ 124 ∧ (124 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_125 (hp : ¬ Nat.Prime 125) :
    ∃ k, 2 ≤ k ∧ k ≤ 125 ∧ (125 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨10, by norm_num, by norm_num, by rw [show Nat.primeCounting 90 = 24 by decide +kernel]; norm_num⟩
private theorem exists_126 (hp : ¬ Nat.Prime 126) :
    ∃ k, 2 ≤ k ∧ k ≤ 126 ∧ (126 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_127 (hp : ¬ Nat.Prime 127) :
    ∃ k, 2 ≤ k ∧ k ≤ 127 ∧ (127 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_128 (hp : ¬ Nat.Prime 128) :
    ∃ k, 2 ≤ k ∧ k ≤ 128 ∧ (128 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_129 (hp : ¬ Nat.Prime 129) :
    ∃ k, 2 ≤ k ∧ k ≤ 129 ∧ (129 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_130 (hp : ¬ Nat.Prime 130) :
    ∃ k, 2 ≤ k ∧ k ≤ 130 ∧ (130 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_131 (hp : ¬ Nat.Prime 131) :
    ∃ k, 2 ≤ k ∧ k ≤ 131 ∧ (131 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_132 (hp : ¬ Nat.Prime 132) :
    ∃ k, 2 ≤ k ∧ k ≤ 132 ∧ (132 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_133 (hp : ¬ Nat.Prime 133) :
    ∃ k, 2 ≤ k ∧ k ≤ 133 ∧ (133 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_134 (hp : ¬ Nat.Prime 134) :
    ∃ k, 2 ≤ k ∧ k ≤ 134 ∧ (134 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_135 (hp : ¬ Nat.Prime 135) :
    ∃ k, 2 ≤ k ∧ k ≤ 135 ∧ (135 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_136 (hp : ¬ Nat.Prime 136) :
    ∃ k, 2 ≤ k ∧ k ≤ 136 ∧ (136 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_137 (hp : ¬ Nat.Prime 137) :
    ∃ k, 2 ≤ k ∧ k ≤ 137 ∧ (137 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_138 (hp : ¬ Nat.Prime 138) :
    ∃ k, 2 ≤ k ∧ k ≤ 138 ∧ (138 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_139 (hp : ¬ Nat.Prime 139) :
    ∃ k, 2 ≤ k ∧ k ≤ 139 ∧ (139 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_140 (hp : ¬ Nat.Prime 140) :
    ∃ k, 2 ≤ k ∧ k ≤ 140 ∧ (140 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨22, by norm_num, by norm_num, by rw [show Nat.primeCounting 462 = 89 by decide +kernel]; norm_num⟩
private theorem exists_141 (hp : ¬ Nat.Prime 141) :
    ∃ k, 2 ≤ k ∧ k ≤ 141 ∧ (141 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_142 (hp : ¬ Nat.Prime 142) :
    ∃ k, 2 ≤ k ∧ k ≤ 142 ∧ (142 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨21, by norm_num, by norm_num, by rw [show Nat.primeCounting 420 = 81 by decide +kernel]; norm_num⟩
private theorem exists_143 (hp : ¬ Nat.Prime 143) :
    ∃ k, 2 ≤ k ∧ k ≤ 143 ∧ (143 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_144 (hp : ¬ Nat.Prime 144) :
    ∃ k, 2 ≤ k ∧ k ≤ 144 ∧ (144 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_145 (hp : ¬ Nat.Prime 145) :
    ∃ k, 2 ≤ k ∧ k ≤ 145 ∧ (145 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨13, by norm_num, by norm_num, by rw [show Nat.primeCounting 156 = 36 by decide +kernel]; norm_num⟩
private theorem exists_146 (hp : ¬ Nat.Prime 146) :
    ∃ k, 2 ≤ k ∧ k ≤ 146 ∧ (146 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_147 (hp : ¬ Nat.Prime 147) :
    ∃ k, 2 ≤ k ∧ k ≤ 147 ∧ (147 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_148 (hp : ¬ Nat.Prime 148) :
    ∃ k, 2 ≤ k ∧ k ≤ 148 ∧ (148 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_149 (hp : ¬ Nat.Prime 149) :
    ∃ k, 2 ≤ k ∧ k ≤ 149 ∧ (149 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_150 (hp : ¬ Nat.Prime 150) :
    ∃ k, 2 ≤ k ∧ k ≤ 150 ∧ (150 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_151 (hp : ¬ Nat.Prime 151) :
    ∃ k, 2 ≤ k ∧ k ≤ 151 ∧ (151 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_152 (hp : ¬ Nat.Prime 152) :
    ∃ k, 2 ≤ k ∧ k ≤ 152 ∧ (152 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_153 (hp : ¬ Nat.Prime 153) :
    ∃ k, 2 ≤ k ∧ k ≤ 153 ∧ (153 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_154 (hp : ¬ Nat.Prime 154) :
    ∃ k, 2 ≤ k ∧ k ≤ 154 ∧ (154 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_155 (hp : ¬ Nat.Prime 155) :
    ∃ k, 2 ≤ k ∧ k ≤ 155 ∧ (155 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_156 (hp : ¬ Nat.Prime 156) :
    ∃ k, 2 ≤ k ∧ k ≤ 156 ∧ (156 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_157 (hp : ¬ Nat.Prime 157) :
    ∃ k, 2 ≤ k ∧ k ≤ 157 ∧ (157 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_158 (hp : ¬ Nat.Prime 158) :
    ∃ k, 2 ≤ k ∧ k ≤ 158 ∧ (158 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_159 (hp : ¬ Nat.Prime 159) :
    ∃ k, 2 ≤ k ∧ k ≤ 159 ∧ (159 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_160 (hp : ¬ Nat.Prime 160) :
    ∃ k, 2 ≤ k ∧ k ≤ 160 ∧ (160 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_161 (hp : ¬ Nat.Prime 161) :
    ∃ k, 2 ≤ k ∧ k ≤ 161 ∧ (161 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨9, by norm_num, by norm_num, by rw [show Nat.primeCounting 72 = 20 by decide +kernel]; norm_num⟩
private theorem exists_162 (hp : ¬ Nat.Prime 162) :
    ∃ k, 2 ≤ k ∧ k ≤ 162 ∧ (162 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_163 (hp : ¬ Nat.Prime 163) :
    ∃ k, 2 ≤ k ∧ k ≤ 163 ∧ (163 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_164 (hp : ¬ Nat.Prime 164) :
    ∃ k, 2 ≤ k ∧ k ≤ 164 ∧ (164 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_165 (hp : ¬ Nat.Prime 165) :
    ∃ k, 2 ≤ k ∧ k ≤ 165 ∧ (165 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_166 (hp : ¬ Nat.Prime 166) :
    ∃ k, 2 ≤ k ∧ k ≤ 166 ∧ (166 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_167 (hp : ¬ Nat.Prime 167) :
    ∃ k, 2 ≤ k ∧ k ≤ 167 ∧ (167 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_168 (hp : ¬ Nat.Prime 168) :
    ∃ k, 2 ≤ k ∧ k ≤ 168 ∧ (168 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_169 (hp : ¬ Nat.Prime 169) :
    ∃ k, 2 ≤ k ∧ k ≤ 169 ∧ (169 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨6, by norm_num, by norm_num, by rw [show Nat.primeCounting 30 = 10 by decide +kernel]; norm_num⟩
private theorem exists_170 (hp : ¬ Nat.Prime 170) :
    ∃ k, 2 ≤ k ∧ k ≤ 170 ∧ (170 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_171 (hp : ¬ Nat.Prime 171) :
    ∃ k, 2 ≤ k ∧ k ≤ 171 ∧ (171 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨5, by norm_num, by norm_num, by rw [show Nat.primeCounting 20 = 8 by decide +kernel]; norm_num⟩
private theorem exists_172 (hp : ¬ Nat.Prime 172) :
    ∃ k, 2 ≤ k ∧ k ≤ 172 ∧ (172 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_173 (hp : ¬ Nat.Prime 173) :
    ∃ k, 2 ≤ k ∧ k ≤ 173 ∧ (173 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_174 (hp : ¬ Nat.Prime 174) :
    ∃ k, 2 ≤ k ∧ k ≤ 174 ∧ (174 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨4, by norm_num, by norm_num, by rw [show Nat.primeCounting 12 = 5 by decide +kernel]; norm_num⟩
private theorem exists_175 (hp : ¬ Nat.Prime 175) :
    ∃ k, 2 ≤ k ∧ k ≤ 175 ∧ (175 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_176 (hp : ¬ Nat.Prime 176) :
    ∃ k, 2 ≤ k ∧ k ≤ 176 ∧ (176 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨3, by norm_num, by norm_num, by rw [show Nat.primeCounting 6 = 3 by decide +kernel]; norm_num⟩
private theorem exists_177 (hp : ¬ Nat.Prime 177) :
    ∃ k, 2 ≤ k ∧ k ≤ 177 ∧ (177 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨8, by norm_num, by norm_num, by rw [show Nat.primeCounting 56 = 16 by decide +kernel]; norm_num⟩
private theorem exists_178 (hp : ¬ Nat.Prime 178) :
    ∃ k, 2 ≤ k ∧ k ≤ 178 ∧ (178 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_179 (hp : ¬ Nat.Prime 179) :
    ∃ k, 2 ≤ k ∧ k ≤ 179 ∧ (179 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_180 (hp : ¬ Nat.Prime 180) :
    ∃ k, 2 ≤ k ∧ k ≤ 180 ∧ (180 + Nat.primeCounting (k * (k - 1))).Prime :=
  ⟨2, by norm_num, by norm_num, by rw [show Nat.primeCounting 2 = 1 by decide +kernel]; norm_num⟩
private theorem exists_181 (hp : ¬ Nat.Prime 181) :
    ∃ k, 2 ≤ k ∧ k ≤ 181 ∧ (181 + Nat.primeCounting (k * (k - 1))).Prime :=
  absurd (by norm_num) hp
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_2 hp
  · exact exists_3 hp
  · exact exists_4 hp
  · exact exists_5 hp
  · exact exists_6 hp
  · exact exists_7 hp
  · exact exists_8 hp
  · exact exists_9 hp
  · exact exists_10 hp
  · exact exists_11 hp
  · exact exists_12 hp
  · exact exists_13 hp
  · exact exists_14 hp
  · exact exists_15 hp
  · exact exists_16 hp
  · exact exists_17 hp
  · exact exists_18 hp
  · exact exists_19 hp
  · exact exists_20 hp
  · exact exists_21 hp
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_22 hp
  · exact exists_23 hp
  · exact exists_24 hp
  · exact exists_25 hp
  · exact exists_26 hp
  · exact exists_27 hp
  · exact exists_28 hp
  · exact exists_29 hp
  · exact exists_30 hp
  · exact exists_31 hp
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
  · exact exists_41 hp
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_42 hp
  · exact exists_43 hp
  · exact exists_44 hp
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
  · exact exists_61 hp
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
  · exact exists_81 hp
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
  · exact exists_101 hp
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
  · exact exists_121 hp
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
  · exact exists_141 hp
private theorem exists_block_142_161 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 161) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
  · exact exists_151 hp
  · exact exists_152 hp
  · exact exists_153 hp
  · exact exists_154 hp
  · exact exists_155 hp
  · exact exists_156 hp
  · exact exists_157 hp
  · exact exists_158 hp
  · exact exists_159 hp
  · exact exists_160 hp
  · exact exists_161 hp
private theorem exists_block_162_181 (n : ℕ) (hlo : 162 ≤ n) (hhi : n ≤ 181) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  interval_cases n
  · exact exists_162 hp
  · exact exists_163 hp
  · exact exists_164 hp
  · exact exists_165 hp
  · exact exists_166 hp
  · exact exists_167 hp
  · exact exists_168 hp
  · exact exists_169 hp
  · exact exists_170 hp
  · exact exists_171 hp
  · exact exists_172 hp
  · exact exists_173 hp
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
  · exact exists_181 hp

private theorem exists_of_range (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 181) (hp : ¬ Nat.Prime n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n hn (Nat.lt_succ_iff.mp h22) hp
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42) hp
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62) hp
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82) hp
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102) hp
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122) hp
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142) hp
  rcases Nat.lt_or_ge n 162 with h162 | h162
  · exact exists_block_142_161 n h142 (Nat.lt_succ_iff.mp h162) hp
  exact exists_block_162_181 n h162 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 181 → 1 < n → ¬ Nat.Prime n →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime

def H2 : Prop :=
  ∀ n : ℕ, 181 < n → 1 < n → ¬ Nat.Prime n →
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ (n + Nat.primeCounting (k * (k - 1))).Prime

theorem H1_holds : H1 := by
  intro n hn hN hl hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a237595_R1.H2 := by
  intro h1 h2 n hl hp
  rcases Nat.lt_or_ge 181 n with h | h
  · exact h2 n h hl hp
  · exact h1 n (by omega) h hl hp

end OMA.R_oeis_a237595_R1_H2_R1
