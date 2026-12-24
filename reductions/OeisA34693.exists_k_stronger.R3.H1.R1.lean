import OMAReductions.R_OeisA34693_exists_k_stronger_R3
import Mathlib

/-
  Explicit witnesses for 1 ≤ n ≤ 180 of H1 of OeisA34693.exists_k_stronger.R3.
  The leftover is the same statement for 180 < n ≤ 10^9.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R3_H1_R1

private theorem exists_1 : ∃ k : ℕ, (k - 1) ^ 4 < 1 ^ 3 ∧ (1 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_2 : ∃ k : ℕ, (k - 1) ^ 4 < 2 ^ 3 ∧ (2 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ k : ℕ, (k - 1) ^ 4 < 3 ^ 3 ∧ (3 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ k : ℕ, (k - 1) ^ 4 < 4 ^ 3 ∧ (4 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ k : ℕ, (k - 1) ^ 4 < 5 ^ 3 ∧ (5 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ k : ℕ, (k - 1) ^ 4 < 6 ^ 3 ∧ (6 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ k : ℕ, (k - 1) ^ 4 < 7 ^ 3 ∧ (7 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ k : ℕ, (k - 1) ^ 4 < 8 ^ 3 ∧ (8 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ k : ℕ, (k - 1) ^ 4 < 9 ^ 3 ∧ (9 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ k : ℕ, (k - 1) ^ 4 < 10 ^ 3 ∧ (10 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ k : ℕ, (k - 1) ^ 4 < 11 ^ 3 ∧ (11 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ k : ℕ, (k - 1) ^ 4 < 12 ^ 3 ∧ (12 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ k : ℕ, (k - 1) ^ 4 < 13 ^ 3 ∧ (13 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ k : ℕ, (k - 1) ^ 4 < 14 ^ 3 ∧ (14 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ k : ℕ, (k - 1) ^ 4 < 15 ^ 3 ∧ (15 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ k : ℕ, (k - 1) ^ 4 < 16 ^ 3 ∧ (16 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ k : ℕ, (k - 1) ^ 4 < 17 ^ 3 ∧ (17 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ k : ℕ, (k - 1) ^ 4 < 18 ^ 3 ∧ (18 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ k : ℕ, (k - 1) ^ 4 < 19 ^ 3 ∧ (19 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ k : ℕ, (k - 1) ^ 4 < 20 ^ 3 ∧ (20 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ k : ℕ, (k - 1) ^ 4 < 21 ^ 3 ∧ (21 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ k : ℕ, (k - 1) ^ 4 < 22 ^ 3 ∧ (22 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ k : ℕ, (k - 1) ^ 4 < 23 ^ 3 ∧ (23 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ k : ℕ, (k - 1) ^ 4 < 24 ^ 3 ∧ (24 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ k : ℕ, (k - 1) ^ 4 < 25 ^ 3 ∧ (25 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ k : ℕ, (k - 1) ^ 4 < 26 ^ 3 ∧ (26 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ k : ℕ, (k - 1) ^ 4 < 27 ^ 3 ∧ (27 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ k : ℕ, (k - 1) ^ 4 < 28 ^ 3 ∧ (28 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ k : ℕ, (k - 1) ^ 4 < 29 ^ 3 ∧ (29 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ k : ℕ, (k - 1) ^ 4 < 30 ^ 3 ∧ (30 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ k : ℕ, (k - 1) ^ 4 < 31 ^ 3 ∧ (31 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ k : ℕ, (k - 1) ^ 4 < 32 ^ 3 ∧ (32 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ k : ℕ, (k - 1) ^ 4 < 33 ^ 3 ∧ (33 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ k : ℕ, (k - 1) ^ 4 < 34 ^ 3 ∧ (34 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ k : ℕ, (k - 1) ^ 4 < 35 ^ 3 ∧ (35 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ k : ℕ, (k - 1) ^ 4 < 36 ^ 3 ∧ (36 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ k : ℕ, (k - 1) ^ 4 < 37 ^ 3 ∧ (37 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ k : ℕ, (k - 1) ^ 4 < 38 ^ 3 ∧ (38 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ k : ℕ, (k - 1) ^ 4 < 39 ^ 3 ∧ (39 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ k : ℕ, (k - 1) ^ 4 < 40 ^ 3 ∧ (40 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ k : ℕ, (k - 1) ^ 4 < 41 ^ 3 ∧ (41 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ k : ℕ, (k - 1) ^ 4 < 42 ^ 3 ∧ (42 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ k : ℕ, (k - 1) ^ 4 < 43 ^ 3 ∧ (43 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ k : ℕ, (k - 1) ^ 4 < 44 ^ 3 ∧ (44 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ k : ℕ, (k - 1) ^ 4 < 45 ^ 3 ∧ (45 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ k : ℕ, (k - 1) ^ 4 < 46 ^ 3 ∧ (46 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ k : ℕ, (k - 1) ^ 4 < 47 ^ 3 ∧ (47 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ k : ℕ, (k - 1) ^ 4 < 48 ^ 3 ∧ (48 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ k : ℕ, (k - 1) ^ 4 < 49 ^ 3 ∧ (49 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ k : ℕ, (k - 1) ^ 4 < 50 ^ 3 ∧ (50 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ k : ℕ, (k - 1) ^ 4 < 51 ^ 3 ∧ (51 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ k : ℕ, (k - 1) ^ 4 < 52 ^ 3 ∧ (52 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ k : ℕ, (k - 1) ^ 4 < 53 ^ 3 ∧ (53 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ k : ℕ, (k - 1) ^ 4 < 54 ^ 3 ∧ (54 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ k : ℕ, (k - 1) ^ 4 < 55 ^ 3 ∧ (55 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ k : ℕ, (k - 1) ^ 4 < 56 ^ 3 ∧ (56 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ k : ℕ, (k - 1) ^ 4 < 57 ^ 3 ∧ (57 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ k : ℕ, (k - 1) ^ 4 < 58 ^ 3 ∧ (58 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ k : ℕ, (k - 1) ^ 4 < 59 ^ 3 ∧ (59 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ k : ℕ, (k - 1) ^ 4 < 60 ^ 3 ∧ (60 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ k : ℕ, (k - 1) ^ 4 < 61 ^ 3 ∧ (61 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ k : ℕ, (k - 1) ^ 4 < 62 ^ 3 ∧ (62 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ k : ℕ, (k - 1) ^ 4 < 63 ^ 3 ∧ (63 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ k : ℕ, (k - 1) ^ 4 < 64 ^ 3 ∧ (64 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ k : ℕ, (k - 1) ^ 4 < 65 ^ 3 ∧ (65 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ k : ℕ, (k - 1) ^ 4 < 66 ^ 3 ∧ (66 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ k : ℕ, (k - 1) ^ 4 < 67 ^ 3 ∧ (67 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ k : ℕ, (k - 1) ^ 4 < 68 ^ 3 ∧ (68 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ k : ℕ, (k - 1) ^ 4 < 69 ^ 3 ∧ (69 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ k : ℕ, (k - 1) ^ 4 < 70 ^ 3 ∧ (70 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ k : ℕ, (k - 1) ^ 4 < 71 ^ 3 ∧ (71 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ k : ℕ, (k - 1) ^ 4 < 72 ^ 3 ∧ (72 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ k : ℕ, (k - 1) ^ 4 < 73 ^ 3 ∧ (73 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ k : ℕ, (k - 1) ^ 4 < 74 ^ 3 ∧ (74 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ k : ℕ, (k - 1) ^ 4 < 75 ^ 3 ∧ (75 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ k : ℕ, (k - 1) ^ 4 < 76 ^ 3 ∧ (76 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ k : ℕ, (k - 1) ^ 4 < 77 ^ 3 ∧ (77 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ k : ℕ, (k - 1) ^ 4 < 78 ^ 3 ∧ (78 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ k : ℕ, (k - 1) ^ 4 < 79 ^ 3 ∧ (79 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ k : ℕ, (k - 1) ^ 4 < 80 ^ 3 ∧ (80 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ k : ℕ, (k - 1) ^ 4 < 81 ^ 3 ∧ (81 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ k : ℕ, (k - 1) ^ 4 < 82 ^ 3 ∧ (82 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ k : ℕ, (k - 1) ^ 4 < 83 ^ 3 ∧ (83 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ k : ℕ, (k - 1) ^ 4 < 84 ^ 3 ∧ (84 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ k : ℕ, (k - 1) ^ 4 < 85 ^ 3 ∧ (85 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ k : ℕ, (k - 1) ^ 4 < 86 ^ 3 ∧ (86 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ k : ℕ, (k - 1) ^ 4 < 87 ^ 3 ∧ (87 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ k : ℕ, (k - 1) ^ 4 < 88 ^ 3 ∧ (88 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ k : ℕ, (k - 1) ^ 4 < 89 ^ 3 ∧ (89 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ k : ℕ, (k - 1) ^ 4 < 90 ^ 3 ∧ (90 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ k : ℕ, (k - 1) ^ 4 < 91 ^ 3 ∧ (91 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ k : ℕ, (k - 1) ^ 4 < 92 ^ 3 ∧ (92 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ k : ℕ, (k - 1) ^ 4 < 93 ^ 3 ∧ (93 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ k : ℕ, (k - 1) ^ 4 < 94 ^ 3 ∧ (94 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ k : ℕ, (k - 1) ^ 4 < 95 ^ 3 ∧ (95 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ k : ℕ, (k - 1) ^ 4 < 96 ^ 3 ∧ (96 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ k : ℕ, (k - 1) ^ 4 < 97 ^ 3 ∧ (97 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ k : ℕ, (k - 1) ^ 4 < 98 ^ 3 ∧ (98 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ k : ℕ, (k - 1) ^ 4 < 99 ^ 3 ∧ (99 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ k : ℕ, (k - 1) ^ 4 < 100 ^ 3 ∧ (100 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ k : ℕ, (k - 1) ^ 4 < 101 ^ 3 ∧ (101 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ k : ℕ, (k - 1) ^ 4 < 102 ^ 3 ∧ (102 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ k : ℕ, (k - 1) ^ 4 < 103 ^ 3 ∧ (103 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ k : ℕ, (k - 1) ^ 4 < 104 ^ 3 ∧ (104 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ k : ℕ, (k - 1) ^ 4 < 105 ^ 3 ∧ (105 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ k : ℕ, (k - 1) ^ 4 < 106 ^ 3 ∧ (106 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ k : ℕ, (k - 1) ^ 4 < 107 ^ 3 ∧ (107 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ k : ℕ, (k - 1) ^ 4 < 108 ^ 3 ∧ (108 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ k : ℕ, (k - 1) ^ 4 < 109 ^ 3 ∧ (109 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ k : ℕ, (k - 1) ^ 4 < 110 ^ 3 ∧ (110 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ k : ℕ, (k - 1) ^ 4 < 111 ^ 3 ∧ (111 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ k : ℕ, (k - 1) ^ 4 < 112 ^ 3 ∧ (112 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ k : ℕ, (k - 1) ^ 4 < 113 ^ 3 ∧ (113 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ k : ℕ, (k - 1) ^ 4 < 114 ^ 3 ∧ (114 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ k : ℕ, (k - 1) ^ 4 < 115 ^ 3 ∧ (115 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ k : ℕ, (k - 1) ^ 4 < 116 ^ 3 ∧ (116 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ k : ℕ, (k - 1) ^ 4 < 117 ^ 3 ∧ (117 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ k : ℕ, (k - 1) ^ 4 < 118 ^ 3 ∧ (118 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ k : ℕ, (k - 1) ^ 4 < 119 ^ 3 ∧ (119 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ k : ℕ, (k - 1) ^ 4 < 120 ^ 3 ∧ (120 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ k : ℕ, (k - 1) ^ 4 < 121 ^ 3 ∧ (121 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ k : ℕ, (k - 1) ^ 4 < 122 ^ 3 ∧ (122 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ k : ℕ, (k - 1) ^ 4 < 123 ^ 3 ∧ (123 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ k : ℕ, (k - 1) ^ 4 < 124 ^ 3 ∧ (124 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ k : ℕ, (k - 1) ^ 4 < 125 ^ 3 ∧ (125 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ k : ℕ, (k - 1) ^ 4 < 126 ^ 3 ∧ (126 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ k : ℕ, (k - 1) ^ 4 < 127 ^ 3 ∧ (127 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ k : ℕ, (k - 1) ^ 4 < 128 ^ 3 ∧ (128 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ k : ℕ, (k - 1) ^ 4 < 129 ^ 3 ∧ (129 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ k : ℕ, (k - 1) ^ 4 < 130 ^ 3 ∧ (130 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ k : ℕ, (k - 1) ^ 4 < 131 ^ 3 ∧ (131 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ k : ℕ, (k - 1) ^ 4 < 132 ^ 3 ∧ (132 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ k : ℕ, (k - 1) ^ 4 < 133 ^ 3 ∧ (133 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ k : ℕ, (k - 1) ^ 4 < 134 ^ 3 ∧ (134 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ k : ℕ, (k - 1) ^ 4 < 135 ^ 3 ∧ (135 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ k : ℕ, (k - 1) ^ 4 < 136 ^ 3 ∧ (136 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ k : ℕ, (k - 1) ^ 4 < 137 ^ 3 ∧ (137 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ k : ℕ, (k - 1) ^ 4 < 138 ^ 3 ∧ (138 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ k : ℕ, (k - 1) ^ 4 < 139 ^ 3 ∧ (139 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ k : ℕ, (k - 1) ^ 4 < 140 ^ 3 ∧ (140 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ k : ℕ, (k - 1) ^ 4 < 141 ^ 3 ∧ (141 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ k : ℕ, (k - 1) ^ 4 < 142 ^ 3 ∧ (142 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ k : ℕ, (k - 1) ^ 4 < 143 ^ 3 ∧ (143 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ k : ℕ, (k - 1) ^ 4 < 144 ^ 3 ∧ (144 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ k : ℕ, (k - 1) ^ 4 < 145 ^ 3 ∧ (145 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ k : ℕ, (k - 1) ^ 4 < 146 ^ 3 ∧ (146 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ k : ℕ, (k - 1) ^ 4 < 147 ^ 3 ∧ (147 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ k : ℕ, (k - 1) ^ 4 < 148 ^ 3 ∧ (148 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ k : ℕ, (k - 1) ^ 4 < 149 ^ 3 ∧ (149 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ k : ℕ, (k - 1) ^ 4 < 150 ^ 3 ∧ (150 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ k : ℕ, (k - 1) ^ 4 < 151 ^ 3 ∧ (151 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ k : ℕ, (k - 1) ^ 4 < 152 ^ 3 ∧ (152 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ k : ℕ, (k - 1) ^ 4 < 153 ^ 3 ∧ (153 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ k : ℕ, (k - 1) ^ 4 < 154 ^ 3 ∧ (154 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ k : ℕ, (k - 1) ^ 4 < 155 ^ 3 ∧ (155 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ k : ℕ, (k - 1) ^ 4 < 156 ^ 3 ∧ (156 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ k : ℕ, (k - 1) ^ 4 < 157 ^ 3 ∧ (157 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ k : ℕ, (k - 1) ^ 4 < 158 ^ 3 ∧ (158 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ k : ℕ, (k - 1) ^ 4 < 159 ^ 3 ∧ (159 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ k : ℕ, (k - 1) ^ 4 < 160 ^ 3 ∧ (160 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ k : ℕ, (k - 1) ^ 4 < 161 ^ 3 ∧ (161 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ k : ℕ, (k - 1) ^ 4 < 162 ^ 3 ∧ (162 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ k : ℕ, (k - 1) ^ 4 < 163 ^ 3 ∧ (163 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ k : ℕ, (k - 1) ^ 4 < 164 ^ 3 ∧ (164 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ k : ℕ, (k - 1) ^ 4 < 165 ^ 3 ∧ (165 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ k : ℕ, (k - 1) ^ 4 < 166 ^ 3 ∧ (166 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ k : ℕ, (k - 1) ^ 4 < 167 ^ 3 ∧ (167 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ k : ℕ, (k - 1) ^ 4 < 168 ^ 3 ∧ (168 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ k : ℕ, (k - 1) ^ 4 < 169 ^ 3 ∧ (169 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ k : ℕ, (k - 1) ^ 4 < 170 ^ 3 ∧ (170 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ k : ℕ, (k - 1) ^ 4 < 171 ^ 3 ∧ (171 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ k : ℕ, (k - 1) ^ 4 < 172 ^ 3 ∧ (172 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ k : ℕ, (k - 1) ^ 4 < 173 ^ 3 ∧ (173 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ k : ℕ, (k - 1) ^ 4 < 174 ^ 3 ∧ (174 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ k : ℕ, (k - 1) ^ 4 < 175 ^ 3 ∧ (175 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ k : ℕ, (k - 1) ^ 4 < 176 ^ 3 ∧ (176 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ k : ℕ, (k - 1) ^ 4 < 177 ^ 3 ∧ (177 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ k : ℕ, (k - 1) ^ 4 < 178 ^ 3 ∧ (178 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ k : ℕ, (k - 1) ^ 4 < 179 ^ 3 ∧ (179 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ k : ℕ, (k - 1) ^ 4 < 180 ^ 3 ∧ (180 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_20
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_40
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_60
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_80
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_100
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_140
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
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
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180

private theorem exists_of_range (n : ℕ) (hlo : 1 ≤ n) (hN : n ≤ 180) :
    ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hlo (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41)
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61)
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161)
  exact exists_block_161_180 n h161 hN

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 180 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → n ≤ 10 ^ 9 → ∃ k : ℕ, (k - 1) ^ 4 < n ^ 3 ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  exact exists_of_range n (by omega) hhi

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R3.H1 := by
  intro h1 h2 n hlo hhi
  rcases Nat.lt_or_ge 180 n with h | h
  · exact h2 n h hhi
  · exact h1 n hlo h

end OMA.R_OeisA34693_exists_k_stronger_R3_H1_R1
