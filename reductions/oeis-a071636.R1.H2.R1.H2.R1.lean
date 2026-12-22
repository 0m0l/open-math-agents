import OMAReductions.R_oeis_a071636_R1_H2_R1
import Mathlib

/-
  Every k with 12 ≤ k ≤ 161 has a ≤ k with 24a + 1 and 24(k - a) + 13 prime.
  The leftover is every k > 161.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H2_R1

private theorem exists_12 : ∃ a ≤ 12, (24 * a + 1).Prime ∧ (24 * (12 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ a ≤ 13, (24 * a + 1).Prime ∧ (24 * (13 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ a ≤ 14, (24 * a + 1).Prime ∧ (24 * (14 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ a ≤ 15, (24 * a + 1).Prime ∧ (24 * (15 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ a ≤ 16, (24 * a + 1).Prime ∧ (24 * (16 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ a ≤ 17, (24 * a + 1).Prime ∧ (24 * (17 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ a ≤ 18, (24 * a + 1).Prime ∧ (24 * (18 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ a ≤ 19, (24 * a + 1).Prime ∧ (24 * (19 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ a ≤ 20, (24 * a + 1).Prime ∧ (24 * (20 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ a ≤ 21, (24 * a + 1).Prime ∧ (24 * (21 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ a ≤ 22, (24 * a + 1).Prime ∧ (24 * (22 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ a ≤ 23, (24 * a + 1).Prime ∧ (24 * (23 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ a ≤ 24, (24 * a + 1).Prime ∧ (24 * (24 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ a ≤ 25, (24 * a + 1).Prime ∧ (24 * (25 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ a ≤ 26, (24 * a + 1).Prime ∧ (24 * (26 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ a ≤ 27, (24 * a + 1).Prime ∧ (24 * (27 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ a ≤ 28, (24 * a + 1).Prime ∧ (24 * (28 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ a ≤ 29, (24 * a + 1).Prime ∧ (24 * (29 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ a ≤ 30, (24 * a + 1).Prime ∧ (24 * (30 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ a ≤ 31, (24 * a + 1).Prime ∧ (24 * (31 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ a ≤ 32, (24 * a + 1).Prime ∧ (24 * (32 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ a ≤ 33, (24 * a + 1).Prime ∧ (24 * (33 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ a ≤ 34, (24 * a + 1).Prime ∧ (24 * (34 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ a ≤ 35, (24 * a + 1).Prime ∧ (24 * (35 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ a ≤ 36, (24 * a + 1).Prime ∧ (24 * (36 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ a ≤ 37, (24 * a + 1).Prime ∧ (24 * (37 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ a ≤ 38, (24 * a + 1).Prime ∧ (24 * (38 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ a ≤ 39, (24 * a + 1).Prime ∧ (24 * (39 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ a ≤ 40, (24 * a + 1).Prime ∧ (24 * (40 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ a ≤ 41, (24 * a + 1).Prime ∧ (24 * (41 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ a ≤ 42, (24 * a + 1).Prime ∧ (24 * (42 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ a ≤ 43, (24 * a + 1).Prime ∧ (24 * (43 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ a ≤ 44, (24 * a + 1).Prime ∧ (24 * (44 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ a ≤ 45, (24 * a + 1).Prime ∧ (24 * (45 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ a ≤ 46, (24 * a + 1).Prime ∧ (24 * (46 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ a ≤ 47, (24 * a + 1).Prime ∧ (24 * (47 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ a ≤ 48, (24 * a + 1).Prime ∧ (24 * (48 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ a ≤ 49, (24 * a + 1).Prime ∧ (24 * (49 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ a ≤ 50, (24 * a + 1).Prime ∧ (24 * (50 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ a ≤ 51, (24 * a + 1).Prime ∧ (24 * (51 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ a ≤ 52, (24 * a + 1).Prime ∧ (24 * (52 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ a ≤ 53, (24 * a + 1).Prime ∧ (24 * (53 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ a ≤ 54, (24 * a + 1).Prime ∧ (24 * (54 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ a ≤ 55, (24 * a + 1).Prime ∧ (24 * (55 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ a ≤ 56, (24 * a + 1).Prime ∧ (24 * (56 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ a ≤ 57, (24 * a + 1).Prime ∧ (24 * (57 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ a ≤ 58, (24 * a + 1).Prime ∧ (24 * (58 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ a ≤ 59, (24 * a + 1).Prime ∧ (24 * (59 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ a ≤ 60, (24 * a + 1).Prime ∧ (24 * (60 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ a ≤ 61, (24 * a + 1).Prime ∧ (24 * (61 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ a ≤ 62, (24 * a + 1).Prime ∧ (24 * (62 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ a ≤ 63, (24 * a + 1).Prime ∧ (24 * (63 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ a ≤ 64, (24 * a + 1).Prime ∧ (24 * (64 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ a ≤ 65, (24 * a + 1).Prime ∧ (24 * (65 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ a ≤ 66, (24 * a + 1).Prime ∧ (24 * (66 - a) + 13).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ a ≤ 67, (24 * a + 1).Prime ∧ (24 * (67 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ a ≤ 68, (24 * a + 1).Prime ∧ (24 * (68 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ a ≤ 69, (24 * a + 1).Prime ∧ (24 * (69 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ a ≤ 70, (24 * a + 1).Prime ∧ (24 * (70 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ a ≤ 71, (24 * a + 1).Prime ∧ (24 * (71 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ a ≤ 72, (24 * a + 1).Prime ∧ (24 * (72 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ a ≤ 73, (24 * a + 1).Prime ∧ (24 * (73 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ a ≤ 74, (24 * a + 1).Prime ∧ (24 * (74 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ a ≤ 75, (24 * a + 1).Prime ∧ (24 * (75 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ a ≤ 76, (24 * a + 1).Prime ∧ (24 * (76 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ a ≤ 77, (24 * a + 1).Prime ∧ (24 * (77 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ a ≤ 78, (24 * a + 1).Prime ∧ (24 * (78 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ a ≤ 79, (24 * a + 1).Prime ∧ (24 * (79 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ a ≤ 80, (24 * a + 1).Prime ∧ (24 * (80 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ a ≤ 81, (24 * a + 1).Prime ∧ (24 * (81 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ a ≤ 82, (24 * a + 1).Prime ∧ (24 * (82 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ a ≤ 83, (24 * a + 1).Prime ∧ (24 * (83 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ a ≤ 84, (24 * a + 1).Prime ∧ (24 * (84 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ a ≤ 85, (24 * a + 1).Prime ∧ (24 * (85 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ a ≤ 86, (24 * a + 1).Prime ∧ (24 * (86 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ a ≤ 87, (24 * a + 1).Prime ∧ (24 * (87 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ a ≤ 88, (24 * a + 1).Prime ∧ (24 * (88 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ a ≤ 89, (24 * a + 1).Prime ∧ (24 * (89 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ a ≤ 90, (24 * a + 1).Prime ∧ (24 * (90 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ a ≤ 91, (24 * a + 1).Prime ∧ (24 * (91 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ a ≤ 92, (24 * a + 1).Prime ∧ (24 * (92 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ a ≤ 93, (24 * a + 1).Prime ∧ (24 * (93 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ a ≤ 94, (24 * a + 1).Prime ∧ (24 * (94 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ a ≤ 95, (24 * a + 1).Prime ∧ (24 * (95 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ a ≤ 96, (24 * a + 1).Prime ∧ (24 * (96 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ a ≤ 97, (24 * a + 1).Prime ∧ (24 * (97 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ a ≤ 98, (24 * a + 1).Prime ∧ (24 * (98 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ a ≤ 99, (24 * a + 1).Prime ∧ (24 * (99 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ a ≤ 100, (24 * a + 1).Prime ∧ (24 * (100 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ a ≤ 101, (24 * a + 1).Prime ∧ (24 * (101 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ a ≤ 102, (24 * a + 1).Prime ∧ (24 * (102 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ a ≤ 103, (24 * a + 1).Prime ∧ (24 * (103 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ a ≤ 104, (24 * a + 1).Prime ∧ (24 * (104 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ a ≤ 105, (24 * a + 1).Prime ∧ (24 * (105 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ a ≤ 106, (24 * a + 1).Prime ∧ (24 * (106 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ a ≤ 107, (24 * a + 1).Prime ∧ (24 * (107 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ a ≤ 108, (24 * a + 1).Prime ∧ (24 * (108 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ a ≤ 109, (24 * a + 1).Prime ∧ (24 * (109 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ a ≤ 110, (24 * a + 1).Prime ∧ (24 * (110 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ a ≤ 111, (24 * a + 1).Prime ∧ (24 * (111 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ a ≤ 112, (24 * a + 1).Prime ∧ (24 * (112 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ a ≤ 113, (24 * a + 1).Prime ∧ (24 * (113 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ a ≤ 114, (24 * a + 1).Prime ∧ (24 * (114 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ a ≤ 115, (24 * a + 1).Prime ∧ (24 * (115 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ a ≤ 116, (24 * a + 1).Prime ∧ (24 * (116 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ a ≤ 117, (24 * a + 1).Prime ∧ (24 * (117 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ a ≤ 118, (24 * a + 1).Prime ∧ (24 * (118 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ a ≤ 119, (24 * a + 1).Prime ∧ (24 * (119 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ a ≤ 120, (24 * a + 1).Prime ∧ (24 * (120 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ a ≤ 121, (24 * a + 1).Prime ∧ (24 * (121 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ a ≤ 122, (24 * a + 1).Prime ∧ (24 * (122 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ a ≤ 123, (24 * a + 1).Prime ∧ (24 * (123 - a) + 13).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ a ≤ 124, (24 * a + 1).Prime ∧ (24 * (124 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ a ≤ 125, (24 * a + 1).Prime ∧ (24 * (125 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ a ≤ 126, (24 * a + 1).Prime ∧ (24 * (126 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ a ≤ 127, (24 * a + 1).Prime ∧ (24 * (127 - a) + 13).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ a ≤ 128, (24 * a + 1).Prime ∧ (24 * (128 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ a ≤ 129, (24 * a + 1).Prime ∧ (24 * (129 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ a ≤ 130, (24 * a + 1).Prime ∧ (24 * (130 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ a ≤ 131, (24 * a + 1).Prime ∧ (24 * (131 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ a ≤ 132, (24 * a + 1).Prime ∧ (24 * (132 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ a ≤ 133, (24 * a + 1).Prime ∧ (24 * (133 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ a ≤ 134, (24 * a + 1).Prime ∧ (24 * (134 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ a ≤ 135, (24 * a + 1).Prime ∧ (24 * (135 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ a ≤ 136, (24 * a + 1).Prime ∧ (24 * (136 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ a ≤ 137, (24 * a + 1).Prime ∧ (24 * (137 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ a ≤ 138, (24 * a + 1).Prime ∧ (24 * (138 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ a ≤ 139, (24 * a + 1).Prime ∧ (24 * (139 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ a ≤ 140, (24 * a + 1).Prime ∧ (24 * (140 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ a ≤ 141, (24 * a + 1).Prime ∧ (24 * (141 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ a ≤ 142, (24 * a + 1).Prime ∧ (24 * (142 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ a ≤ 143, (24 * a + 1).Prime ∧ (24 * (143 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ a ≤ 144, (24 * a + 1).Prime ∧ (24 * (144 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ a ≤ 145, (24 * a + 1).Prime ∧ (24 * (145 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ a ≤ 146, (24 * a + 1).Prime ∧ (24 * (146 - a) + 13).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ a ≤ 147, (24 * a + 1).Prime ∧ (24 * (147 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ a ≤ 148, (24 * a + 1).Prime ∧ (24 * (148 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ a ≤ 149, (24 * a + 1).Prime ∧ (24 * (149 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ a ≤ 150, (24 * a + 1).Prime ∧ (24 * (150 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ a ≤ 151, (24 * a + 1).Prime ∧ (24 * (151 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ a ≤ 152, (24 * a + 1).Prime ∧ (24 * (152 - a) + 13).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ a ≤ 153, (24 * a + 1).Prime ∧ (24 * (153 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ a ≤ 154, (24 * a + 1).Prime ∧ (24 * (154 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ a ≤ 155, (24 * a + 1).Prime ∧ (24 * (155 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ a ≤ 156, (24 * a + 1).Prime ∧ (24 * (156 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ a ≤ 157, (24 * a + 1).Prime ∧ (24 * (157 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ a ≤ 158, (24 * a + 1).Prime ∧ (24 * (158 - a) + 13).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ a ≤ 159, (24 * a + 1).Prime ∧ (24 * (159 - a) + 13).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ a ≤ 160, (24 * a + 1).Prime ∧ (24 * (160 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ a ≤ 161, (24 * a + 1).Prime ∧ (24 * (161 - a) + 13).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_12_31 (k : ℕ) (hlo : 12 ≤ k) (hhi : k ≤ 31) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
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
private theorem exists_block_32_51 (k : ℕ) (hlo : 32 ≤ k) (hhi : k ≤ 51) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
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
private theorem exists_block_52_71 (k : ℕ) (hlo : 52 ≤ k) (hhi : k ≤ 71) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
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
private theorem exists_block_72_91 (k : ℕ) (hlo : 72 ≤ k) (hhi : k ≤ 91) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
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
private theorem exists_block_92_111 (k : ℕ) (hlo : 92 ≤ k) (hhi : k ≤ 111) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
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
private theorem exists_block_112_131 (k : ℕ) (hlo : 112 ≤ k) (hhi : k ≤ 131) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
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
private theorem exists_block_132_151 (k : ℕ) (hlo : 132 ≤ k) (hhi : k ≤ 151) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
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
  · exact exists_151
private theorem exists_block_152_161 (k : ℕ) (hlo : 152 ≤ k) (hhi : k ≤ 161) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  interval_cases k
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161

private theorem exists_of_range (k : ℕ) (hn : 11 < k) (hN : k ≤ 161) :
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  rcases Nat.lt_or_ge k 32 with h32 | h32
  · exact exists_block_12_31 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h32)
  rcases Nat.lt_or_ge k 52 with h52 | h52
  · exact exists_block_32_51 k h32 (Nat.lt_succ_iff.mp h52)
  rcases Nat.lt_or_ge k 72 with h72 | h72
  · exact exists_block_52_71 k h52 (Nat.lt_succ_iff.mp h72)
  rcases Nat.lt_or_ge k 92 with h92 | h92
  · exact exists_block_72_91 k h72 (Nat.lt_succ_iff.mp h92)
  rcases Nat.lt_or_ge k 112 with h112 | h112
  · exact exists_block_92_111 k h92 (Nat.lt_succ_iff.mp h112)
  rcases Nat.lt_or_ge k 132 with h132 | h132
  · exact exists_block_112_131 k h112 (Nat.lt_succ_iff.mp h132)
  rcases Nat.lt_or_ge k 152 with h152 | h152
  · exact exists_block_132_151 k h132 (Nat.lt_succ_iff.mp h152)
  exact exists_block_152_161 k h152 hN

def H1 : Prop :=
  ∀ k : ℕ, 12 ≤ k → k ≤ 161 → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

def H2 : Prop :=
  ∀ k : ℕ, 161 < k → ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

theorem H1_holds : H1 := by
  intro k hk hK
  exact exists_of_range k hk hK

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 161 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a071636_R1_H2_R1_H2_R1
