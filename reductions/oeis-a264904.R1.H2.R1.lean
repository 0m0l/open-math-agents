import OMAReductions.R_oeis_a264904_R1
import Mathlib

/-
  Every m with 2 ≤ m ≤ 151: if m is odd some 0 < x < m - x has x^2 + (m - x)^2 prime.
  The leftover is every m > 151.
-/

namespace OMA.R_oeis_a264904_R1_H2_R1

private theorem exists_2 (ho : Odd 2) : ∃ x : ℕ, 0 < x ∧ x < 2 - x ∧ (x ^ 2 + (2 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_3 (ho : Odd 3) : ∃ x : ℕ, 0 < x ∧ x < 3 - x ∧ (x ^ 2 + (3 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 (ho : Odd 4) : ∃ x : ℕ, 0 < x ∧ x < 4 - x ∧ (x ^ 2 + (4 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_5 (ho : Odd 5) : ∃ x : ℕ, 0 < x ∧ x < 5 - x ∧ (x ^ 2 + (5 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 (ho : Odd 6) : ∃ x : ℕ, 0 < x ∧ x < 6 - x ∧ (x ^ 2 + (6 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_7 (ho : Odd 7) : ∃ x : ℕ, 0 < x ∧ x < 7 - x ∧ (x ^ 2 + (7 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 (ho : Odd 8) : ∃ x : ℕ, 0 < x ∧ x < 8 - x ∧ (x ^ 2 + (8 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_9 (ho : Odd 9) : ∃ x : ℕ, 0 < x ∧ x < 9 - x ∧ (x ^ 2 + (9 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 (ho : Odd 10) : ∃ x : ℕ, 0 < x ∧ x < 10 - x ∧ (x ^ 2 + (10 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_11 (ho : Odd 11) : ∃ x : ℕ, 0 < x ∧ x < 11 - x ∧ (x ^ 2 + (11 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 (ho : Odd 12) : ∃ x : ℕ, 0 < x ∧ x < 12 - x ∧ (x ^ 2 + (12 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_13 (ho : Odd 13) : ∃ x : ℕ, 0 < x ∧ x < 13 - x ∧ (x ^ 2 + (13 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 (ho : Odd 14) : ∃ x : ℕ, 0 < x ∧ x < 14 - x ∧ (x ^ 2 + (14 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_15 (ho : Odd 15) : ∃ x : ℕ, 0 < x ∧ x < 15 - x ∧ (x ^ 2 + (15 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 (ho : Odd 16) : ∃ x : ℕ, 0 < x ∧ x < 16 - x ∧ (x ^ 2 + (16 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_17 (ho : Odd 17) : ∃ x : ℕ, 0 < x ∧ x < 17 - x ∧ (x ^ 2 + (17 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 (ho : Odd 18) : ∃ x : ℕ, 0 < x ∧ x < 18 - x ∧ (x ^ 2 + (18 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_19 (ho : Odd 19) : ∃ x : ℕ, 0 < x ∧ x < 19 - x ∧ (x ^ 2 + (19 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 (ho : Odd 20) : ∃ x : ℕ, 0 < x ∧ x < 20 - x ∧ (x ^ 2 + (20 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_21 (ho : Odd 21) : ∃ x : ℕ, 0 < x ∧ x < 21 - x ∧ (x ^ 2 + (21 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 (ho : Odd 22) : ∃ x : ℕ, 0 < x ∧ x < 22 - x ∧ (x ^ 2 + (22 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_23 (ho : Odd 23) : ∃ x : ℕ, 0 < x ∧ x < 23 - x ∧ (x ^ 2 + (23 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 (ho : Odd 24) : ∃ x : ℕ, 0 < x ∧ x < 24 - x ∧ (x ^ 2 + (24 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_25 (ho : Odd 25) : ∃ x : ℕ, 0 < x ∧ x < 25 - x ∧ (x ^ 2 + (25 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 (ho : Odd 26) : ∃ x : ℕ, 0 < x ∧ x < 26 - x ∧ (x ^ 2 + (26 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_27 (ho : Odd 27) : ∃ x : ℕ, 0 < x ∧ x < 27 - x ∧ (x ^ 2 + (27 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 (ho : Odd 28) : ∃ x : ℕ, 0 < x ∧ x < 28 - x ∧ (x ^ 2 + (28 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_29 (ho : Odd 29) : ∃ x : ℕ, 0 < x ∧ x < 29 - x ∧ (x ^ 2 + (29 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 (ho : Odd 30) : ∃ x : ℕ, 0 < x ∧ x < 30 - x ∧ (x ^ 2 + (30 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_31 (ho : Odd 31) : ∃ x : ℕ, 0 < x ∧ x < 31 - x ∧ (x ^ 2 + (31 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 (ho : Odd 32) : ∃ x : ℕ, 0 < x ∧ x < 32 - x ∧ (x ^ 2 + (32 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_33 (ho : Odd 33) : ∃ x : ℕ, 0 < x ∧ x < 33 - x ∧ (x ^ 2 + (33 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 (ho : Odd 34) : ∃ x : ℕ, 0 < x ∧ x < 34 - x ∧ (x ^ 2 + (34 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_35 (ho : Odd 35) : ∃ x : ℕ, 0 < x ∧ x < 35 - x ∧ (x ^ 2 + (35 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 (ho : Odd 36) : ∃ x : ℕ, 0 < x ∧ x < 36 - x ∧ (x ^ 2 + (36 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_37 (ho : Odd 37) : ∃ x : ℕ, 0 < x ∧ x < 37 - x ∧ (x ^ 2 + (37 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 (ho : Odd 38) : ∃ x : ℕ, 0 < x ∧ x < 38 - x ∧ (x ^ 2 + (38 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_39 (ho : Odd 39) : ∃ x : ℕ, 0 < x ∧ x < 39 - x ∧ (x ^ 2 + (39 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 (ho : Odd 40) : ∃ x : ℕ, 0 < x ∧ x < 40 - x ∧ (x ^ 2 + (40 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_41 (ho : Odd 41) : ∃ x : ℕ, 0 < x ∧ x < 41 - x ∧ (x ^ 2 + (41 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 (ho : Odd 42) : ∃ x : ℕ, 0 < x ∧ x < 42 - x ∧ (x ^ 2 + (42 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_43 (ho : Odd 43) : ∃ x : ℕ, 0 < x ∧ x < 43 - x ∧ (x ^ 2 + (43 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 (ho : Odd 44) : ∃ x : ℕ, 0 < x ∧ x < 44 - x ∧ (x ^ 2 + (44 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_45 (ho : Odd 45) : ∃ x : ℕ, 0 < x ∧ x < 45 - x ∧ (x ^ 2 + (45 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 (ho : Odd 46) : ∃ x : ℕ, 0 < x ∧ x < 46 - x ∧ (x ^ 2 + (46 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_47 (ho : Odd 47) : ∃ x : ℕ, 0 < x ∧ x < 47 - x ∧ (x ^ 2 + (47 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 (ho : Odd 48) : ∃ x : ℕ, 0 < x ∧ x < 48 - x ∧ (x ^ 2 + (48 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_49 (ho : Odd 49) : ∃ x : ℕ, 0 < x ∧ x < 49 - x ∧ (x ^ 2 + (49 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 (ho : Odd 50) : ∃ x : ℕ, 0 < x ∧ x < 50 - x ∧ (x ^ 2 + (50 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_51 (ho : Odd 51) : ∃ x : ℕ, 0 < x ∧ x < 51 - x ∧ (x ^ 2 + (51 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 (ho : Odd 52) : ∃ x : ℕ, 0 < x ∧ x < 52 - x ∧ (x ^ 2 + (52 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_53 (ho : Odd 53) : ∃ x : ℕ, 0 < x ∧ x < 53 - x ∧ (x ^ 2 + (53 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 (ho : Odd 54) : ∃ x : ℕ, 0 < x ∧ x < 54 - x ∧ (x ^ 2 + (54 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_55 (ho : Odd 55) : ∃ x : ℕ, 0 < x ∧ x < 55 - x ∧ (x ^ 2 + (55 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 (ho : Odd 56) : ∃ x : ℕ, 0 < x ∧ x < 56 - x ∧ (x ^ 2 + (56 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_57 (ho : Odd 57) : ∃ x : ℕ, 0 < x ∧ x < 57 - x ∧ (x ^ 2 + (57 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 (ho : Odd 58) : ∃ x : ℕ, 0 < x ∧ x < 58 - x ∧ (x ^ 2 + (58 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_59 (ho : Odd 59) : ∃ x : ℕ, 0 < x ∧ x < 59 - x ∧ (x ^ 2 + (59 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 (ho : Odd 60) : ∃ x : ℕ, 0 < x ∧ x < 60 - x ∧ (x ^ 2 + (60 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_61 (ho : Odd 61) : ∃ x : ℕ, 0 < x ∧ x < 61 - x ∧ (x ^ 2 + (61 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 (ho : Odd 62) : ∃ x : ℕ, 0 < x ∧ x < 62 - x ∧ (x ^ 2 + (62 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_63 (ho : Odd 63) : ∃ x : ℕ, 0 < x ∧ x < 63 - x ∧ (x ^ 2 + (63 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 (ho : Odd 64) : ∃ x : ℕ, 0 < x ∧ x < 64 - x ∧ (x ^ 2 + (64 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) : ∃ x : ℕ, 0 < x ∧ x < 65 - x ∧ (x ^ 2 + (65 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ x : ℕ, 0 < x ∧ x < 66 - x ∧ (x ^ 2 + (66 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) : ∃ x : ℕ, 0 < x ∧ x < 67 - x ∧ (x ^ 2 + (67 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ x : ℕ, 0 < x ∧ x < 68 - x ∧ (x ^ 2 + (68 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) : ∃ x : ℕ, 0 < x ∧ x < 69 - x ∧ (x ^ 2 + (69 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ x : ℕ, 0 < x ∧ x < 70 - x ∧ (x ^ 2 + (70 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) : ∃ x : ℕ, 0 < x ∧ x < 71 - x ∧ (x ^ 2 + (71 - x) ^ 2).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ x : ℕ, 0 < x ∧ x < 72 - x ∧ (x ^ 2 + (72 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) : ∃ x : ℕ, 0 < x ∧ x < 73 - x ∧ (x ^ 2 + (73 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ x : ℕ, 0 < x ∧ x < 74 - x ∧ (x ^ 2 + (74 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) : ∃ x : ℕ, 0 < x ∧ x < 75 - x ∧ (x ^ 2 + (75 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ x : ℕ, 0 < x ∧ x < 76 - x ∧ (x ^ 2 + (76 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) : ∃ x : ℕ, 0 < x ∧ x < 77 - x ∧ (x ^ 2 + (77 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ x : ℕ, 0 < x ∧ x < 78 - x ∧ (x ^ 2 + (78 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) : ∃ x : ℕ, 0 < x ∧ x < 79 - x ∧ (x ^ 2 + (79 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ x : ℕ, 0 < x ∧ x < 80 - x ∧ (x ^ 2 + (80 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) : ∃ x : ℕ, 0 < x ∧ x < 81 - x ∧ (x ^ 2 + (81 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ x : ℕ, 0 < x ∧ x < 82 - x ∧ (x ^ 2 + (82 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) : ∃ x : ℕ, 0 < x ∧ x < 83 - x ∧ (x ^ 2 + (83 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ x : ℕ, 0 < x ∧ x < 84 - x ∧ (x ^ 2 + (84 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) : ∃ x : ℕ, 0 < x ∧ x < 85 - x ∧ (x ^ 2 + (85 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ x : ℕ, 0 < x ∧ x < 86 - x ∧ (x ^ 2 + (86 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) : ∃ x : ℕ, 0 < x ∧ x < 87 - x ∧ (x ^ 2 + (87 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ x : ℕ, 0 < x ∧ x < 88 - x ∧ (x ^ 2 + (88 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) : ∃ x : ℕ, 0 < x ∧ x < 89 - x ∧ (x ^ 2 + (89 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ x : ℕ, 0 < x ∧ x < 90 - x ∧ (x ^ 2 + (90 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) : ∃ x : ℕ, 0 < x ∧ x < 91 - x ∧ (x ^ 2 + (91 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ x : ℕ, 0 < x ∧ x < 92 - x ∧ (x ^ 2 + (92 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) : ∃ x : ℕ, 0 < x ∧ x < 93 - x ∧ (x ^ 2 + (93 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ x : ℕ, 0 < x ∧ x < 94 - x ∧ (x ^ 2 + (94 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) : ∃ x : ℕ, 0 < x ∧ x < 95 - x ∧ (x ^ 2 + (95 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ x : ℕ, 0 < x ∧ x < 96 - x ∧ (x ^ 2 + (96 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) : ∃ x : ℕ, 0 < x ∧ x < 97 - x ∧ (x ^ 2 + (97 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ x : ℕ, 0 < x ∧ x < 98 - x ∧ (x ^ 2 + (98 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) : ∃ x : ℕ, 0 < x ∧ x < 99 - x ∧ (x ^ 2 + (99 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ x : ℕ, 0 < x ∧ x < 100 - x ∧ (x ^ 2 + (100 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) : ∃ x : ℕ, 0 < x ∧ x < 101 - x ∧ (x ^ 2 + (101 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ x : ℕ, 0 < x ∧ x < 102 - x ∧ (x ^ 2 + (102 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) : ∃ x : ℕ, 0 < x ∧ x < 103 - x ∧ (x ^ 2 + (103 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ x : ℕ, 0 < x ∧ x < 104 - x ∧ (x ^ 2 + (104 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) : ∃ x : ℕ, 0 < x ∧ x < 105 - x ∧ (x ^ 2 + (105 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ x : ℕ, 0 < x ∧ x < 106 - x ∧ (x ^ 2 + (106 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) : ∃ x : ℕ, 0 < x ∧ x < 107 - x ∧ (x ^ 2 + (107 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ x : ℕ, 0 < x ∧ x < 108 - x ∧ (x ^ 2 + (108 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) : ∃ x : ℕ, 0 < x ∧ x < 109 - x ∧ (x ^ 2 + (109 - x) ^ 2).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ x : ℕ, 0 < x ∧ x < 110 - x ∧ (x ^ 2 + (110 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) : ∃ x : ℕ, 0 < x ∧ x < 111 - x ∧ (x ^ 2 + (111 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ x : ℕ, 0 < x ∧ x < 112 - x ∧ (x ^ 2 + (112 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) : ∃ x : ℕ, 0 < x ∧ x < 113 - x ∧ (x ^ 2 + (113 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ x : ℕ, 0 < x ∧ x < 114 - x ∧ (x ^ 2 + (114 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) : ∃ x : ℕ, 0 < x ∧ x < 115 - x ∧ (x ^ 2 + (115 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ x : ℕ, 0 < x ∧ x < 116 - x ∧ (x ^ 2 + (116 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) : ∃ x : ℕ, 0 < x ∧ x < 117 - x ∧ (x ^ 2 + (117 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ x : ℕ, 0 < x ∧ x < 118 - x ∧ (x ^ 2 + (118 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) : ∃ x : ℕ, 0 < x ∧ x < 119 - x ∧ (x ^ 2 + (119 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ x : ℕ, 0 < x ∧ x < 120 - x ∧ (x ^ 2 + (120 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) : ∃ x : ℕ, 0 < x ∧ x < 121 - x ∧ (x ^ 2 + (121 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ x : ℕ, 0 < x ∧ x < 122 - x ∧ (x ^ 2 + (122 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) : ∃ x : ℕ, 0 < x ∧ x < 123 - x ∧ (x ^ 2 + (123 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ x : ℕ, 0 < x ∧ x < 124 - x ∧ (x ^ 2 + (124 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) : ∃ x : ℕ, 0 < x ∧ x < 125 - x ∧ (x ^ 2 + (125 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ x : ℕ, 0 < x ∧ x < 126 - x ∧ (x ^ 2 + (126 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) : ∃ x : ℕ, 0 < x ∧ x < 127 - x ∧ (x ^ 2 + (127 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ x : ℕ, 0 < x ∧ x < 128 - x ∧ (x ^ 2 + (128 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) : ∃ x : ℕ, 0 < x ∧ x < 129 - x ∧ (x ^ 2 + (129 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ x : ℕ, 0 < x ∧ x < 130 - x ∧ (x ^ 2 + (130 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) : ∃ x : ℕ, 0 < x ∧ x < 131 - x ∧ (x ^ 2 + (131 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ x : ℕ, 0 < x ∧ x < 132 - x ∧ (x ^ 2 + (132 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) : ∃ x : ℕ, 0 < x ∧ x < 133 - x ∧ (x ^ 2 + (133 - x) ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ x : ℕ, 0 < x ∧ x < 134 - x ∧ (x ^ 2 + (134 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) : ∃ x : ℕ, 0 < x ∧ x < 135 - x ∧ (x ^ 2 + (135 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ x : ℕ, 0 < x ∧ x < 136 - x ∧ (x ^ 2 + (136 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) : ∃ x : ℕ, 0 < x ∧ x < 137 - x ∧ (x ^ 2 + (137 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ x : ℕ, 0 < x ∧ x < 138 - x ∧ (x ^ 2 + (138 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) : ∃ x : ℕ, 0 < x ∧ x < 139 - x ∧ (x ^ 2 + (139 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ x : ℕ, 0 < x ∧ x < 140 - x ∧ (x ^ 2 + (140 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) : ∃ x : ℕ, 0 < x ∧ x < 141 - x ∧ (x ^ 2 + (141 - x) ^ 2).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ x : ℕ, 0 < x ∧ x < 142 - x ∧ (x ^ 2 + (142 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) : ∃ x : ℕ, 0 < x ∧ x < 143 - x ∧ (x ^ 2 + (143 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ x : ℕ, 0 < x ∧ x < 144 - x ∧ (x ^ 2 + (144 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) : ∃ x : ℕ, 0 < x ∧ x < 145 - x ∧ (x ^ 2 + (145 - x) ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ x : ℕ, 0 < x ∧ x < 146 - x ∧ (x ^ 2 + (146 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) : ∃ x : ℕ, 0 < x ∧ x < 147 - x ∧ (x ^ 2 + (147 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ x : ℕ, 0 < x ∧ x < 148 - x ∧ (x ^ 2 + (148 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) : ∃ x : ℕ, 0 < x ∧ x < 149 - x ∧ (x ^ 2 + (149 - x) ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ x : ℕ, 0 < x ∧ x < 150 - x ∧ (x ^ 2 + (150 - x) ^ 2).Prime :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) : ∃ x : ℕ, 0 < x ∧ x < 151 - x ∧ (x ^ 2 + (151 - x) ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 21) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_2 ho
  · exact exists_3 ho
  · exact exists_4 ho
  · exact exists_5 ho
  · exact exists_6 ho
  · exact exists_7 ho
  · exact exists_8 ho
  · exact exists_9 ho
  · exact exists_10 ho
  · exact exists_11 ho
  · exact exists_12 ho
  · exact exists_13 ho
  · exact exists_14 ho
  · exact exists_15 ho
  · exact exists_16 ho
  · exact exists_17 ho
  · exact exists_18 ho
  · exact exists_19 ho
  · exact exists_20 ho
  · exact exists_21 ho
private theorem exists_block_22_41 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 41) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_22 ho
  · exact exists_23 ho
  · exact exists_24 ho
  · exact exists_25 ho
  · exact exists_26 ho
  · exact exists_27 ho
  · exact exists_28 ho
  · exact exists_29 ho
  · exact exists_30 ho
  · exact exists_31 ho
  · exact exists_32 ho
  · exact exists_33 ho
  · exact exists_34 ho
  · exact exists_35 ho
  · exact exists_36 ho
  · exact exists_37 ho
  · exact exists_38 ho
  · exact exists_39 ho
  · exact exists_40 ho
  · exact exists_41 ho
private theorem exists_block_42_61 (m : ℕ) (hlo : 42 ≤ m) (hhi : m ≤ 61) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_42 ho
  · exact exists_43 ho
  · exact exists_44 ho
  · exact exists_45 ho
  · exact exists_46 ho
  · exact exists_47 ho
  · exact exists_48 ho
  · exact exists_49 ho
  · exact exists_50 ho
  · exact exists_51 ho
  · exact exists_52 ho
  · exact exists_53 ho
  · exact exists_54 ho
  · exact exists_55 ho
  · exact exists_56 ho
  · exact exists_57 ho
  · exact exists_58 ho
  · exact exists_59 ho
  · exact exists_60 ho
  · exact exists_61 ho
private theorem exists_block_62_81 (m : ℕ) (hlo : 62 ≤ m) (hhi : m ≤ 81) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_62 ho
  · exact exists_63 ho
  · exact exists_64 ho
  · exact exists_65 ho
  · exact exists_66 ho
  · exact exists_67 ho
  · exact exists_68 ho
  · exact exists_69 ho
  · exact exists_70 ho
  · exact exists_71 ho
  · exact exists_72 ho
  · exact exists_73 ho
  · exact exists_74 ho
  · exact exists_75 ho
  · exact exists_76 ho
  · exact exists_77 ho
  · exact exists_78 ho
  · exact exists_79 ho
  · exact exists_80 ho
  · exact exists_81 ho
private theorem exists_block_82_101 (m : ℕ) (hlo : 82 ≤ m) (hhi : m ≤ 101) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_82 ho
  · exact exists_83 ho
  · exact exists_84 ho
  · exact exists_85 ho
  · exact exists_86 ho
  · exact exists_87 ho
  · exact exists_88 ho
  · exact exists_89 ho
  · exact exists_90 ho
  · exact exists_91 ho
  · exact exists_92 ho
  · exact exists_93 ho
  · exact exists_94 ho
  · exact exists_95 ho
  · exact exists_96 ho
  · exact exists_97 ho
  · exact exists_98 ho
  · exact exists_99 ho
  · exact exists_100 ho
  · exact exists_101 ho
private theorem exists_block_102_121 (m : ℕ) (hlo : 102 ≤ m) (hhi : m ≤ 121) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_102 ho
  · exact exists_103 ho
  · exact exists_104 ho
  · exact exists_105 ho
  · exact exists_106 ho
  · exact exists_107 ho
  · exact exists_108 ho
  · exact exists_109 ho
  · exact exists_110 ho
  · exact exists_111 ho
  · exact exists_112 ho
  · exact exists_113 ho
  · exact exists_114 ho
  · exact exists_115 ho
  · exact exists_116 ho
  · exact exists_117 ho
  · exact exists_118 ho
  · exact exists_119 ho
  · exact exists_120 ho
  · exact exists_121 ho
private theorem exists_block_122_141 (m : ℕ) (hlo : 122 ≤ m) (hhi : m ≤ 141) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_122 ho
  · exact exists_123 ho
  · exact exists_124 ho
  · exact exists_125 ho
  · exact exists_126 ho
  · exact exists_127 ho
  · exact exists_128 ho
  · exact exists_129 ho
  · exact exists_130 ho
  · exact exists_131 ho
  · exact exists_132 ho
  · exact exists_133 ho
  · exact exists_134 ho
  · exact exists_135 ho
  · exact exists_136 ho
  · exact exists_137 ho
  · exact exists_138 ho
  · exact exists_139 ho
  · exact exists_140 ho
  · exact exists_141 ho
private theorem exists_block_142_151 (m : ℕ) (hlo : 142 ≤ m) (hhi : m ≤ 151) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  interval_cases m
  · exact exists_142 ho
  · exact exists_143 ho
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho

private theorem exists_of_range (m : ℕ) (hn : 1 < m) (hN : m ≤ 151) (ho : Odd m) :
    ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime := by
  rcases Nat.lt_or_ge m 22 with h22 | h22
  · exact exists_block_2_21 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22) ho
  rcases Nat.lt_or_ge m 42 with h42 | h42
  · exact exists_block_22_41 m h22 (Nat.lt_succ_iff.mp h42) ho
  rcases Nat.lt_or_ge m 62 with h62 | h62
  · exact exists_block_42_61 m h42 (Nat.lt_succ_iff.mp h62) ho
  rcases Nat.lt_or_ge m 82 with h82 | h82
  · exact exists_block_62_81 m h62 (Nat.lt_succ_iff.mp h82) ho
  rcases Nat.lt_or_ge m 102 with h102 | h102
  · exact exists_block_82_101 m h82 (Nat.lt_succ_iff.mp h102) ho
  rcases Nat.lt_or_ge m 122 with h122 | h122
  · exact exists_block_102_121 m h102 (Nat.lt_succ_iff.mp h122) ho
  rcases Nat.lt_or_ge m 142 with h142 | h142
  · exact exists_block_122_141 m h122 (Nat.lt_succ_iff.mp h142) ho
  exact exists_block_142_151 m h142 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 151 → Odd m → ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

def H2 : Prop :=
  ∀ m : ℕ, 151 < m → Odd m → ∃ x : ℕ, 0 < x ∧ x < m - x ∧ (x ^ 2 + (m - x) ^ 2).Prime

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a264904_R1.H2 := by
  intro h1 h2 m ho hl
  rcases Nat.lt_or_ge 151 m with h | h
  · exact h2 m h ho
  · exact h1 m hl h ho

end OMA.R_oeis_a264904_R1_H2_R1
