import OMAReductions.R_oeis_a189025_R1
import Mathlib

/-
  Every even n with 4 ≤ n ≤ 153 has a prime p ≤ n with (n - p)^2 < 4n.
  The leftover is every even n > 153.
-/

namespace OMA.R_oeis_a189025_R1_H1_R1

private theorem exists_4 (he : Even 4) : ∃ p : ℕ, p.Prime ∧ p ≤ 4 ∧ (4 - p) ^ 2 < 4 * 4 :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 (he : Even 5) : ∃ p : ℕ, p.Prime ∧ p ≤ 5 ∧ (5 - p) ^ 2 < 4 * 5 :=
  absurd he (by decide)
private theorem exists_6 (he : Even 6) : ∃ p : ℕ, p.Prime ∧ p ≤ 6 ∧ (6 - p) ^ 2 < 4 * 6 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 (he : Even 7) : ∃ p : ℕ, p.Prime ∧ p ≤ 7 ∧ (7 - p) ^ 2 < 4 * 7 :=
  absurd he (by decide)
private theorem exists_8 (he : Even 8) : ∃ p : ℕ, p.Prime ∧ p ≤ 8 ∧ (8 - p) ^ 2 < 4 * 8 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 (he : Even 9) : ∃ p : ℕ, p.Prime ∧ p ≤ 9 ∧ (9 - p) ^ 2 < 4 * 9 :=
  absurd he (by decide)
private theorem exists_10 (he : Even 10) : ∃ p : ℕ, p.Prime ∧ p ≤ 10 ∧ (10 - p) ^ 2 < 4 * 10 :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 (he : Even 11) : ∃ p : ℕ, p.Prime ∧ p ≤ 11 ∧ (11 - p) ^ 2 < 4 * 11 :=
  absurd he (by decide)
private theorem exists_12 (he : Even 12) : ∃ p : ℕ, p.Prime ∧ p ≤ 12 ∧ (12 - p) ^ 2 < 4 * 12 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 (he : Even 13) : ∃ p : ℕ, p.Prime ∧ p ≤ 13 ∧ (13 - p) ^ 2 < 4 * 13 :=
  absurd he (by decide)
private theorem exists_14 (he : Even 14) : ∃ p : ℕ, p.Prime ∧ p ≤ 14 ∧ (14 - p) ^ 2 < 4 * 14 :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 (he : Even 15) : ∃ p : ℕ, p.Prime ∧ p ≤ 15 ∧ (15 - p) ^ 2 < 4 * 15 :=
  absurd he (by decide)
private theorem exists_16 (he : Even 16) : ∃ p : ℕ, p.Prime ∧ p ≤ 16 ∧ (16 - p) ^ 2 < 4 * 16 :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 (he : Even 17) : ∃ p : ℕ, p.Prime ∧ p ≤ 17 ∧ (17 - p) ^ 2 < 4 * 17 :=
  absurd he (by decide)
private theorem exists_18 (he : Even 18) : ∃ p : ℕ, p.Prime ∧ p ≤ 18 ∧ (18 - p) ^ 2 < 4 * 18 :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 (he : Even 19) : ∃ p : ℕ, p.Prime ∧ p ≤ 19 ∧ (19 - p) ^ 2 < 4 * 19 :=
  absurd he (by decide)
private theorem exists_20 (he : Even 20) : ∃ p : ℕ, p.Prime ∧ p ≤ 20 ∧ (20 - p) ^ 2 < 4 * 20 :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 (he : Even 21) : ∃ p : ℕ, p.Prime ∧ p ≤ 21 ∧ (21 - p) ^ 2 < 4 * 21 :=
  absurd he (by decide)
private theorem exists_22 (he : Even 22) : ∃ p : ℕ, p.Prime ∧ p ≤ 22 ∧ (22 - p) ^ 2 < 4 * 22 :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 (he : Even 23) : ∃ p : ℕ, p.Prime ∧ p ≤ 23 ∧ (23 - p) ^ 2 < 4 * 23 :=
  absurd he (by decide)
private theorem exists_24 (he : Even 24) : ∃ p : ℕ, p.Prime ∧ p ≤ 24 ∧ (24 - p) ^ 2 < 4 * 24 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 (he : Even 25) : ∃ p : ℕ, p.Prime ∧ p ≤ 25 ∧ (25 - p) ^ 2 < 4 * 25 :=
  absurd he (by decide)
private theorem exists_26 (he : Even 26) : ∃ p : ℕ, p.Prime ∧ p ≤ 26 ∧ (26 - p) ^ 2 < 4 * 26 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 (he : Even 27) : ∃ p : ℕ, p.Prime ∧ p ≤ 27 ∧ (27 - p) ^ 2 < 4 * 27 :=
  absurd he (by decide)
private theorem exists_28 (he : Even 28) : ∃ p : ℕ, p.Prime ∧ p ≤ 28 ∧ (28 - p) ^ 2 < 4 * 28 :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 (he : Even 29) : ∃ p : ℕ, p.Prime ∧ p ≤ 29 ∧ (29 - p) ^ 2 < 4 * 29 :=
  absurd he (by decide)
private theorem exists_30 (he : Even 30) : ∃ p : ℕ, p.Prime ∧ p ≤ 30 ∧ (30 - p) ^ 2 < 4 * 30 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 (he : Even 31) : ∃ p : ℕ, p.Prime ∧ p ≤ 31 ∧ (31 - p) ^ 2 < 4 * 31 :=
  absurd he (by decide)
private theorem exists_32 (he : Even 32) : ∃ p : ℕ, p.Prime ∧ p ≤ 32 ∧ (32 - p) ^ 2 < 4 * 32 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : Even 33) : ∃ p : ℕ, p.Prime ∧ p ≤ 33 ∧ (33 - p) ^ 2 < 4 * 33 :=
  absurd he (by decide)
private theorem exists_34 (he : Even 34) : ∃ p : ℕ, p.Prime ∧ p ≤ 34 ∧ (34 - p) ^ 2 < 4 * 34 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : Even 35) : ∃ p : ℕ, p.Prime ∧ p ≤ 35 ∧ (35 - p) ^ 2 < 4 * 35 :=
  absurd he (by decide)
private theorem exists_36 (he : Even 36) : ∃ p : ℕ, p.Prime ∧ p ≤ 36 ∧ (36 - p) ^ 2 < 4 * 36 :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 (he : Even 37) : ∃ p : ℕ, p.Prime ∧ p ≤ 37 ∧ (37 - p) ^ 2 < 4 * 37 :=
  absurd he (by decide)
private theorem exists_38 (he : Even 38) : ∃ p : ℕ, p.Prime ∧ p ≤ 38 ∧ (38 - p) ^ 2 < 4 * 38 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : Even 39) : ∃ p : ℕ, p.Prime ∧ p ≤ 39 ∧ (39 - p) ^ 2 < 4 * 39 :=
  absurd he (by decide)
private theorem exists_40 (he : Even 40) : ∃ p : ℕ, p.Prime ∧ p ≤ 40 ∧ (40 - p) ^ 2 < 4 * 40 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : Even 41) : ∃ p : ℕ, p.Prime ∧ p ≤ 41 ∧ (41 - p) ^ 2 < 4 * 41 :=
  absurd he (by decide)
private theorem exists_42 (he : Even 42) : ∃ p : ℕ, p.Prime ∧ p ≤ 42 ∧ (42 - p) ^ 2 < 4 * 42 :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : Even 43) : ∃ p : ℕ, p.Prime ∧ p ≤ 43 ∧ (43 - p) ^ 2 < 4 * 43 :=
  absurd he (by decide)
private theorem exists_44 (he : Even 44) : ∃ p : ℕ, p.Prime ∧ p ≤ 44 ∧ (44 - p) ^ 2 < 4 * 44 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 (he : Even 45) : ∃ p : ℕ, p.Prime ∧ p ≤ 45 ∧ (45 - p) ^ 2 < 4 * 45 :=
  absurd he (by decide)
private theorem exists_46 (he : Even 46) : ∃ p : ℕ, p.Prime ∧ p ≤ 46 ∧ (46 - p) ^ 2 < 4 * 46 :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : Even 47) : ∃ p : ℕ, p.Prime ∧ p ≤ 47 ∧ (47 - p) ^ 2 < 4 * 47 :=
  absurd he (by decide)
private theorem exists_48 (he : Even 48) : ∃ p : ℕ, p.Prime ∧ p ≤ 48 ∧ (48 - p) ^ 2 < 4 * 48 :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 (he : Even 49) : ∃ p : ℕ, p.Prime ∧ p ≤ 49 ∧ (49 - p) ^ 2 < 4 * 49 :=
  absurd he (by decide)
private theorem exists_50 (he : Even 50) : ∃ p : ℕ, p.Prime ∧ p ≤ 50 ∧ (50 - p) ^ 2 < 4 * 50 :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 (he : Even 51) : ∃ p : ℕ, p.Prime ∧ p ≤ 51 ∧ (51 - p) ^ 2 < 4 * 51 :=
  absurd he (by decide)
private theorem exists_52 (he : Even 52) : ∃ p : ℕ, p.Prime ∧ p ≤ 52 ∧ (52 - p) ^ 2 < 4 * 52 :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : Even 53) : ∃ p : ℕ, p.Prime ∧ p ≤ 53 ∧ (53 - p) ^ 2 < 4 * 53 :=
  absurd he (by decide)
private theorem exists_54 (he : Even 54) : ∃ p : ℕ, p.Prime ∧ p ≤ 54 ∧ (54 - p) ^ 2 < 4 * 54 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 (he : Even 55) : ∃ p : ℕ, p.Prime ∧ p ≤ 55 ∧ (55 - p) ^ 2 < 4 * 55 :=
  absurd he (by decide)
private theorem exists_56 (he : Even 56) : ∃ p : ℕ, p.Prime ∧ p ≤ 56 ∧ (56 - p) ^ 2 < 4 * 56 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 (he : Even 57) : ∃ p : ℕ, p.Prime ∧ p ≤ 57 ∧ (57 - p) ^ 2 < 4 * 57 :=
  absurd he (by decide)
private theorem exists_58 (he : Even 58) : ∃ p : ℕ, p.Prime ∧ p ≤ 58 ∧ (58 - p) ^ 2 < 4 * 58 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : Even 59) : ∃ p : ℕ, p.Prime ∧ p ≤ 59 ∧ (59 - p) ^ 2 < 4 * 59 :=
  absurd he (by decide)
private theorem exists_60 (he : Even 60) : ∃ p : ℕ, p.Prime ∧ p ≤ 60 ∧ (60 - p) ^ 2 < 4 * 60 :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : Even 61) : ∃ p : ℕ, p.Prime ∧ p ≤ 61 ∧ (61 - p) ^ 2 < 4 * 61 :=
  absurd he (by decide)
private theorem exists_62 (he : Even 62) : ∃ p : ℕ, p.Prime ∧ p ≤ 62 ∧ (62 - p) ^ 2 < 4 * 62 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : Even 63) : ∃ p : ℕ, p.Prime ∧ p ≤ 63 ∧ (63 - p) ^ 2 < 4 * 63 :=
  absurd he (by decide)
private theorem exists_64 (he : Even 64) : ∃ p : ℕ, p.Prime ∧ p ≤ 64 ∧ (64 - p) ^ 2 < 4 * 64 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ p : ℕ, p.Prime ∧ p ≤ 65 ∧ (65 - p) ^ 2 < 4 * 65 :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) : ∃ p : ℕ, p.Prime ∧ p ≤ 66 ∧ (66 - p) ^ 2 < 4 * 66 :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ p : ℕ, p.Prime ∧ p ≤ 67 ∧ (67 - p) ^ 2 < 4 * 67 :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) : ∃ p : ℕ, p.Prime ∧ p ≤ 68 ∧ (68 - p) ^ 2 < 4 * 68 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ p : ℕ, p.Prime ∧ p ≤ 69 ∧ (69 - p) ^ 2 < 4 * 69 :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) : ∃ p : ℕ, p.Prime ∧ p ≤ 70 ∧ (70 - p) ^ 2 < 4 * 70 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ p : ℕ, p.Prime ∧ p ≤ 71 ∧ (71 - p) ^ 2 < 4 * 71 :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) : ∃ p : ℕ, p.Prime ∧ p ≤ 72 ∧ (72 - p) ^ 2 < 4 * 72 :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ p : ℕ, p.Prime ∧ p ≤ 73 ∧ (73 - p) ^ 2 < 4 * 73 :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) : ∃ p : ℕ, p.Prime ∧ p ≤ 74 ∧ (74 - p) ^ 2 < 4 * 74 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ p : ℕ, p.Prime ∧ p ≤ 75 ∧ (75 - p) ^ 2 < 4 * 75 :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) : ∃ p : ℕ, p.Prime ∧ p ≤ 76 ∧ (76 - p) ^ 2 < 4 * 76 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ p : ℕ, p.Prime ∧ p ≤ 77 ∧ (77 - p) ^ 2 < 4 * 77 :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) : ∃ p : ℕ, p.Prime ∧ p ≤ 78 ∧ (78 - p) ^ 2 < 4 * 78 :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ p : ℕ, p.Prime ∧ p ≤ 79 ∧ (79 - p) ^ 2 < 4 * 79 :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) : ∃ p : ℕ, p.Prime ∧ p ≤ 80 ∧ (80 - p) ^ 2 < 4 * 80 :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ p : ℕ, p.Prime ∧ p ≤ 81 ∧ (81 - p) ^ 2 < 4 * 81 :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) : ∃ p : ℕ, p.Prime ∧ p ≤ 82 ∧ (82 - p) ^ 2 < 4 * 82 :=
  ⟨79, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ p : ℕ, p.Prime ∧ p ≤ 83 ∧ (83 - p) ^ 2 < 4 * 83 :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) : ∃ p : ℕ, p.Prime ∧ p ≤ 84 ∧ (84 - p) ^ 2 < 4 * 84 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ p : ℕ, p.Prime ∧ p ≤ 85 ∧ (85 - p) ^ 2 < 4 * 85 :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) : ∃ p : ℕ, p.Prime ∧ p ≤ 86 ∧ (86 - p) ^ 2 < 4 * 86 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ p : ℕ, p.Prime ∧ p ≤ 87 ∧ (87 - p) ^ 2 < 4 * 87 :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) : ∃ p : ℕ, p.Prime ∧ p ≤ 88 ∧ (88 - p) ^ 2 < 4 * 88 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ p : ℕ, p.Prime ∧ p ≤ 89 ∧ (89 - p) ^ 2 < 4 * 89 :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) : ∃ p : ℕ, p.Prime ∧ p ≤ 90 ∧ (90 - p) ^ 2 < 4 * 90 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ p : ℕ, p.Prime ∧ p ≤ 91 ∧ (91 - p) ^ 2 < 4 * 91 :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) : ∃ p : ℕ, p.Prime ∧ p ≤ 92 ∧ (92 - p) ^ 2 < 4 * 92 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ p : ℕ, p.Prime ∧ p ≤ 93 ∧ (93 - p) ^ 2 < 4 * 93 :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) : ∃ p : ℕ, p.Prime ∧ p ≤ 94 ∧ (94 - p) ^ 2 < 4 * 94 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ p : ℕ, p.Prime ∧ p ≤ 95 ∧ (95 - p) ^ 2 < 4 * 95 :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) : ∃ p : ℕ, p.Prime ∧ p ≤ 96 ∧ (96 - p) ^ 2 < 4 * 96 :=
  ⟨89, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ p : ℕ, p.Prime ∧ p ≤ 97 ∧ (97 - p) ^ 2 < 4 * 97 :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) : ∃ p : ℕ, p.Prime ∧ p ≤ 98 ∧ (98 - p) ^ 2 < 4 * 98 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ p : ℕ, p.Prime ∧ p ≤ 99 ∧ (99 - p) ^ 2 < 4 * 99 :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) : ∃ p : ℕ, p.Prime ∧ p ≤ 100 ∧ (100 - p) ^ 2 < 4 * 100 :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ p : ℕ, p.Prime ∧ p ≤ 101 ∧ (101 - p) ^ 2 < 4 * 101 :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) : ∃ p : ℕ, p.Prime ∧ p ≤ 102 ∧ (102 - p) ^ 2 < 4 * 102 :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ p : ℕ, p.Prime ∧ p ≤ 103 ∧ (103 - p) ^ 2 < 4 * 103 :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) : ∃ p : ℕ, p.Prime ∧ p ≤ 104 ∧ (104 - p) ^ 2 < 4 * 104 :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ p : ℕ, p.Prime ∧ p ≤ 105 ∧ (105 - p) ^ 2 < 4 * 105 :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) : ∃ p : ℕ, p.Prime ∧ p ≤ 106 ∧ (106 - p) ^ 2 < 4 * 106 :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ p : ℕ, p.Prime ∧ p ≤ 107 ∧ (107 - p) ^ 2 < 4 * 107 :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) : ∃ p : ℕ, p.Prime ∧ p ≤ 108 ∧ (108 - p) ^ 2 < 4 * 108 :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ p : ℕ, p.Prime ∧ p ≤ 109 ∧ (109 - p) ^ 2 < 4 * 109 :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) : ∃ p : ℕ, p.Prime ∧ p ≤ 110 ∧ (110 - p) ^ 2 < 4 * 110 :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ p : ℕ, p.Prime ∧ p ≤ 111 ∧ (111 - p) ^ 2 < 4 * 111 :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) : ∃ p : ℕ, p.Prime ∧ p ≤ 112 ∧ (112 - p) ^ 2 < 4 * 112 :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ p : ℕ, p.Prime ∧ p ≤ 113 ∧ (113 - p) ^ 2 < 4 * 113 :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) : ∃ p : ℕ, p.Prime ∧ p ≤ 114 ∧ (114 - p) ^ 2 < 4 * 114 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ p : ℕ, p.Prime ∧ p ≤ 115 ∧ (115 - p) ^ 2 < 4 * 115 :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) : ∃ p : ℕ, p.Prime ∧ p ≤ 116 ∧ (116 - p) ^ 2 < 4 * 116 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ p : ℕ, p.Prime ∧ p ≤ 117 ∧ (117 - p) ^ 2 < 4 * 117 :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) : ∃ p : ℕ, p.Prime ∧ p ≤ 118 ∧ (118 - p) ^ 2 < 4 * 118 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ p : ℕ, p.Prime ∧ p ≤ 119 ∧ (119 - p) ^ 2 < 4 * 119 :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) : ∃ p : ℕ, p.Prime ∧ p ≤ 120 ∧ (120 - p) ^ 2 < 4 * 120 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ p : ℕ, p.Prime ∧ p ≤ 121 ∧ (121 - p) ^ 2 < 4 * 121 :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) : ∃ p : ℕ, p.Prime ∧ p ≤ 122 ∧ (122 - p) ^ 2 < 4 * 122 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ p : ℕ, p.Prime ∧ p ≤ 123 ∧ (123 - p) ^ 2 < 4 * 123 :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) : ∃ p : ℕ, p.Prime ∧ p ≤ 124 ∧ (124 - p) ^ 2 < 4 * 124 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ p : ℕ, p.Prime ∧ p ≤ 125 ∧ (125 - p) ^ 2 < 4 * 125 :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) : ∃ p : ℕ, p.Prime ∧ p ≤ 126 ∧ (126 - p) ^ 2 < 4 * 126 :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ p : ℕ, p.Prime ∧ p ≤ 127 ∧ (127 - p) ^ 2 < 4 * 127 :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) : ∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ (128 - p) ^ 2 < 4 * 128 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ p : ℕ, p.Prime ∧ p ≤ 129 ∧ (129 - p) ^ 2 < 4 * 129 :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) : ∃ p : ℕ, p.Prime ∧ p ≤ 130 ∧ (130 - p) ^ 2 < 4 * 130 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ p : ℕ, p.Prime ∧ p ≤ 131 ∧ (131 - p) ^ 2 < 4 * 131 :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) : ∃ p : ℕ, p.Prime ∧ p ≤ 132 ∧ (132 - p) ^ 2 < 4 * 132 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ p : ℕ, p.Prime ∧ p ≤ 133 ∧ (133 - p) ^ 2 < 4 * 133 :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) : ∃ p : ℕ, p.Prime ∧ p ≤ 134 ∧ (134 - p) ^ 2 < 4 * 134 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ p : ℕ, p.Prime ∧ p ≤ 135 ∧ (135 - p) ^ 2 < 4 * 135 :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) : ∃ p : ℕ, p.Prime ∧ p ≤ 136 ∧ (136 - p) ^ 2 < 4 * 136 :=
  ⟨131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ p : ℕ, p.Prime ∧ p ≤ 137 ∧ (137 - p) ^ 2 < 4 * 137 :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) : ∃ p : ℕ, p.Prime ∧ p ≤ 138 ∧ (138 - p) ^ 2 < 4 * 138 :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ p : ℕ, p.Prime ∧ p ≤ 139 ∧ (139 - p) ^ 2 < 4 * 139 :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) : ∃ p : ℕ, p.Prime ∧ p ≤ 140 ∧ (140 - p) ^ 2 < 4 * 140 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ p : ℕ, p.Prime ∧ p ≤ 141 ∧ (141 - p) ^ 2 < 4 * 141 :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) : ∃ p : ℕ, p.Prime ∧ p ≤ 142 ∧ (142 - p) ^ 2 < 4 * 142 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ p : ℕ, p.Prime ∧ p ≤ 143 ∧ (143 - p) ^ 2 < 4 * 143 :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) : ∃ p : ℕ, p.Prime ∧ p ≤ 144 ∧ (144 - p) ^ 2 < 4 * 144 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ p : ℕ, p.Prime ∧ p ≤ 145 ∧ (145 - p) ^ 2 < 4 * 145 :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) : ∃ p : ℕ, p.Prime ∧ p ≤ 146 ∧ (146 - p) ^ 2 < 4 * 146 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ p : ℕ, p.Prime ∧ p ≤ 147 ∧ (147 - p) ^ 2 < 4 * 147 :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) : ∃ p : ℕ, p.Prime ∧ p ≤ 148 ∧ (148 - p) ^ 2 < 4 * 148 :=
  ⟨139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ p : ℕ, p.Prime ∧ p ≤ 149 ∧ (149 - p) ^ 2 < 4 * 149 :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) : ∃ p : ℕ, p.Prime ∧ p ≤ 150 ∧ (150 - p) ^ 2 < 4 * 150 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ p : ℕ, p.Prime ∧ p ≤ 151 ∧ (151 - p) ^ 2 < 4 * 151 :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) : ∃ p : ℕ, p.Prime ∧ p ≤ 152 ∧ (152 - p) ^ 2 < 4 * 152 :=
  ⟨151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ p : ℕ, p.Prime ∧ p ≤ 153 ∧ (153 - p) ^ 2 < 4 * 153 :=
  absurd he (by decide)
private theorem exists_block_4_23 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 23) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_4 he
  · exact exists_5 he
  · exact exists_6 he
  · exact exists_7 he
  · exact exists_8 he
  · exact exists_9 he
  · exact exists_10 he
  · exact exists_11 he
  · exact exists_12 he
  · exact exists_13 he
  · exact exists_14 he
  · exact exists_15 he
  · exact exists_16 he
  · exact exists_17 he
  · exact exists_18 he
  · exact exists_19 he
  · exact exists_20 he
  · exact exists_21 he
  · exact exists_22 he
  · exact exists_23 he
private theorem exists_block_24_43 (n : ℕ) (hlo : 24 ≤ n) (hhi : n ≤ 43) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_24 he
  · exact exists_25 he
  · exact exists_26 he
  · exact exists_27 he
  · exact exists_28 he
  · exact exists_29 he
  · exact exists_30 he
  · exact exists_31 he
  · exact exists_32 he
  · exact exists_33 he
  · exact exists_34 he
  · exact exists_35 he
  · exact exists_36 he
  · exact exists_37 he
  · exact exists_38 he
  · exact exists_39 he
  · exact exists_40 he
  · exact exists_41 he
  · exact exists_42 he
  · exact exists_43 he
private theorem exists_block_44_63 (n : ℕ) (hlo : 44 ≤ n) (hhi : n ≤ 63) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_44 he
  · exact exists_45 he
  · exact exists_46 he
  · exact exists_47 he
  · exact exists_48 he
  · exact exists_49 he
  · exact exists_50 he
  · exact exists_51 he
  · exact exists_52 he
  · exact exists_53 he
  · exact exists_54 he
  · exact exists_55 he
  · exact exists_56 he
  · exact exists_57 he
  · exact exists_58 he
  · exact exists_59 he
  · exact exists_60 he
  · exact exists_61 he
  · exact exists_62 he
  · exact exists_63 he
private theorem exists_block_64_83 (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 83) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_64 he
  · exact exists_65 he
  · exact exists_66 he
  · exact exists_67 he
  · exact exists_68 he
  · exact exists_69 he
  · exact exists_70 he
  · exact exists_71 he
  · exact exists_72 he
  · exact exists_73 he
  · exact exists_74 he
  · exact exists_75 he
  · exact exists_76 he
  · exact exists_77 he
  · exact exists_78 he
  · exact exists_79 he
  · exact exists_80 he
  · exact exists_81 he
  · exact exists_82 he
  · exact exists_83 he
private theorem exists_block_84_103 (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 103) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_84 he
  · exact exists_85 he
  · exact exists_86 he
  · exact exists_87 he
  · exact exists_88 he
  · exact exists_89 he
  · exact exists_90 he
  · exact exists_91 he
  · exact exists_92 he
  · exact exists_93 he
  · exact exists_94 he
  · exact exists_95 he
  · exact exists_96 he
  · exact exists_97 he
  · exact exists_98 he
  · exact exists_99 he
  · exact exists_100 he
  · exact exists_101 he
  · exact exists_102 he
  · exact exists_103 he
private theorem exists_block_104_123 (n : ℕ) (hlo : 104 ≤ n) (hhi : n ≤ 123) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_104 he
  · exact exists_105 he
  · exact exists_106 he
  · exact exists_107 he
  · exact exists_108 he
  · exact exists_109 he
  · exact exists_110 he
  · exact exists_111 he
  · exact exists_112 he
  · exact exists_113 he
  · exact exists_114 he
  · exact exists_115 he
  · exact exists_116 he
  · exact exists_117 he
  · exact exists_118 he
  · exact exists_119 he
  · exact exists_120 he
  · exact exists_121 he
  · exact exists_122 he
  · exact exists_123 he
private theorem exists_block_124_143 (n : ℕ) (hlo : 124 ≤ n) (hhi : n ≤ 143) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_124 he
  · exact exists_125 he
  · exact exists_126 he
  · exact exists_127 he
  · exact exists_128 he
  · exact exists_129 he
  · exact exists_130 he
  · exact exists_131 he
  · exact exists_132 he
  · exact exists_133 he
  · exact exists_134 he
  · exact exists_135 he
  · exact exists_136 he
  · exact exists_137 he
  · exact exists_138 he
  · exact exists_139 he
  · exact exists_140 he
  · exact exists_141 he
  · exact exists_142 he
  · exact exists_143 he
private theorem exists_block_144_153 (n : ℕ) (hlo : 144 ≤ n) (hhi : n ≤ 153) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  interval_cases n
  · exact exists_144 he
  · exact exists_145 he
  · exact exists_146 he
  · exact exists_147 he
  · exact exists_148 he
  · exact exists_149 he
  · exact exists_150 he
  · exact exists_151 he
  · exact exists_152 he
  · exact exists_153 he

private theorem exists_of_range (n : ℕ) (hn : 3 < n) (hN : n ≤ 153) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n := by
  rcases Nat.lt_or_ge n 24 with h24 | h24
  · exact exists_block_4_23 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24) he
  rcases Nat.lt_or_ge n 44 with h44 | h44
  · exact exists_block_24_43 n h24 (Nat.lt_succ_iff.mp h44) he
  rcases Nat.lt_or_ge n 64 with h64 | h64
  · exact exists_block_44_63 n h44 (Nat.lt_succ_iff.mp h64) he
  rcases Nat.lt_or_ge n 84 with h84 | h84
  · exact exists_block_64_83 n h64 (Nat.lt_succ_iff.mp h84) he
  rcases Nat.lt_or_ge n 104 with h104 | h104
  · exact exists_block_84_103 n h84 (Nat.lt_succ_iff.mp h104) he
  rcases Nat.lt_or_ge n 124 with h124 | h124
  · exact exists_block_104_123 n h104 (Nat.lt_succ_iff.mp h124) he
  rcases Nat.lt_or_ge n 144 with h144 | h144
  · exact exists_block_124_143 n h124 (Nat.lt_succ_iff.mp h144) he
  exact exists_block_144_153 n h144 hN he

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 153 → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

def H2 : Prop :=
  ∀ n : ℕ, 153 < n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p) ^ 2 < 4 * n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a189025_R1.H1 := by
  intro h1 h2 n hl he
  rcases Nat.lt_or_ge 153 n with h | h
  · exact h2 n h he
  · exact h1 n hl h he

end OMA.R_oeis_a189025_R1_H1_R1
