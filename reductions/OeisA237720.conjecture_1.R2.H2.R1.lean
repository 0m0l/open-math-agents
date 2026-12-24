import OMAReductions.R_OeisA237720_conjecture_1_R2
import Mathlib

/-! Threshold split for H2 of OeisA237720.conjecture_1.R2 at u = 150 (150 cases in [1, 150]). -/

namespace OMA.R_OeisA237720_conjecture_1_R2_H2_R1

private theorem case_1 : ∃ p : ℕ, p.Prime ∧ 1 ^ 2 < p ∧ p < (1 + 1) ^ 2 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_2 : ∃ p : ℕ, p.Prime ∧ 2 ^ 2 < p ∧ p < (2 + 1) ^ 2 :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3 : ∃ p : ℕ, p.Prime ∧ 3 ^ 2 < p ∧ p < (3 + 1) ^ 2 :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem case_4 : ∃ p : ℕ, p.Prime ∧ 4 ^ 2 < p ∧ p < (4 + 1) ^ 2 :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem case_5 : ∃ p : ℕ, p.Prime ∧ 5 ^ 2 < p ∧ p < (5 + 1) ^ 2 :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem case_6 : ∃ p : ℕ, p.Prime ∧ 6 ^ 2 < p ∧ p < (6 + 1) ^ 2 :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem case_7 : ∃ p : ℕ, p.Prime ∧ 7 ^ 2 < p ∧ p < (7 + 1) ^ 2 :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem case_8 : ∃ p : ℕ, p.Prime ∧ 8 ^ 2 < p ∧ p < (8 + 1) ^ 2 :=
  ⟨67, by norm_num, by norm_num, by norm_num⟩
private theorem case_9 : ∃ p : ℕ, p.Prime ∧ 9 ^ 2 < p ∧ p < (9 + 1) ^ 2 :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem case_10 : ∃ p : ℕ, p.Prime ∧ 10 ^ 2 < p ∧ p < (10 + 1) ^ 2 :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem case_11 : ∃ p : ℕ, p.Prime ∧ 11 ^ 2 < p ∧ p < (11 + 1) ^ 2 :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem case_12 : ∃ p : ℕ, p.Prime ∧ 12 ^ 2 < p ∧ p < (12 + 1) ^ 2 :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem case_13 : ∃ p : ℕ, p.Prime ∧ 13 ^ 2 < p ∧ p < (13 + 1) ^ 2 :=
  ⟨173, by norm_num, by norm_num, by norm_num⟩
private theorem case_14 : ∃ p : ℕ, p.Prime ∧ 14 ^ 2 < p ∧ p < (14 + 1) ^ 2 :=
  ⟨197, by norm_num, by norm_num, by norm_num⟩
private theorem case_15 : ∃ p : ℕ, p.Prime ∧ 15 ^ 2 < p ∧ p < (15 + 1) ^ 2 :=
  ⟨227, by norm_num, by norm_num, by norm_num⟩
private theorem case_16 : ∃ p : ℕ, p.Prime ∧ 16 ^ 2 < p ∧ p < (16 + 1) ^ 2 :=
  ⟨257, by norm_num, by norm_num, by norm_num⟩
private theorem case_17 : ∃ p : ℕ, p.Prime ∧ 17 ^ 2 < p ∧ p < (17 + 1) ^ 2 :=
  ⟨293, by norm_num, by norm_num, by norm_num⟩
private theorem case_18 : ∃ p : ℕ, p.Prime ∧ 18 ^ 2 < p ∧ p < (18 + 1) ^ 2 :=
  ⟨331, by norm_num, by norm_num, by norm_num⟩
private theorem case_19 : ∃ p : ℕ, p.Prime ∧ 19 ^ 2 < p ∧ p < (19 + 1) ^ 2 :=
  ⟨367, by norm_num, by norm_num, by norm_num⟩
private theorem case_20 : ∃ p : ℕ, p.Prime ∧ 20 ^ 2 < p ∧ p < (20 + 1) ^ 2 :=
  ⟨401, by norm_num, by norm_num, by norm_num⟩
private theorem case_21 : ∃ p : ℕ, p.Prime ∧ 21 ^ 2 < p ∧ p < (21 + 1) ^ 2 :=
  ⟨443, by norm_num, by norm_num, by norm_num⟩
private theorem case_22 : ∃ p : ℕ, p.Prime ∧ 22 ^ 2 < p ∧ p < (22 + 1) ^ 2 :=
  ⟨487, by norm_num, by norm_num, by norm_num⟩
private theorem case_23 : ∃ p : ℕ, p.Prime ∧ 23 ^ 2 < p ∧ p < (23 + 1) ^ 2 :=
  ⟨541, by norm_num, by norm_num, by norm_num⟩
private theorem case_24 : ∃ p : ℕ, p.Prime ∧ 24 ^ 2 < p ∧ p < (24 + 1) ^ 2 :=
  ⟨577, by norm_num, by norm_num, by norm_num⟩
private theorem case_25 : ∃ p : ℕ, p.Prime ∧ 25 ^ 2 < p ∧ p < (25 + 1) ^ 2 :=
  ⟨631, by norm_num, by norm_num, by norm_num⟩
private theorem case_26 : ∃ p : ℕ, p.Prime ∧ 26 ^ 2 < p ∧ p < (26 + 1) ^ 2 :=
  ⟨677, by norm_num, by norm_num, by norm_num⟩
private theorem case_27 : ∃ p : ℕ, p.Prime ∧ 27 ^ 2 < p ∧ p < (27 + 1) ^ 2 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem case_28 : ∃ p : ℕ, p.Prime ∧ 28 ^ 2 < p ∧ p < (28 + 1) ^ 2 :=
  ⟨787, by norm_num, by norm_num, by norm_num⟩
private theorem case_29 : ∃ p : ℕ, p.Prime ∧ 29 ^ 2 < p ∧ p < (29 + 1) ^ 2 :=
  ⟨853, by norm_num, by norm_num, by norm_num⟩
private theorem case_30 : ∃ p : ℕ, p.Prime ∧ 30 ^ 2 < p ∧ p < (30 + 1) ^ 2 :=
  ⟨907, by norm_num, by norm_num, by norm_num⟩
private theorem case_31 : ∃ p : ℕ, p.Prime ∧ 31 ^ 2 < p ∧ p < (31 + 1) ^ 2 :=
  ⟨967, by norm_num, by norm_num, by norm_num⟩
private theorem case_32 : ∃ p : ℕ, p.Prime ∧ 32 ^ 2 < p ∧ p < (32 + 1) ^ 2 :=
  ⟨1031, by norm_num, by norm_num, by norm_num⟩
private theorem case_33 : ∃ p : ℕ, p.Prime ∧ 33 ^ 2 < p ∧ p < (33 + 1) ^ 2 :=
  ⟨1091, by norm_num, by norm_num, by norm_num⟩
private theorem case_34 : ∃ p : ℕ, p.Prime ∧ 34 ^ 2 < p ∧ p < (34 + 1) ^ 2 :=
  ⟨1163, by norm_num, by norm_num, by norm_num⟩
private theorem case_35 : ∃ p : ℕ, p.Prime ∧ 35 ^ 2 < p ∧ p < (35 + 1) ^ 2 :=
  ⟨1229, by norm_num, by norm_num, by norm_num⟩
private theorem case_36 : ∃ p : ℕ, p.Prime ∧ 36 ^ 2 < p ∧ p < (36 + 1) ^ 2 :=
  ⟨1297, by norm_num, by norm_num, by norm_num⟩
private theorem case_37 : ∃ p : ℕ, p.Prime ∧ 37 ^ 2 < p ∧ p < (37 + 1) ^ 2 :=
  ⟨1373, by norm_num, by norm_num, by norm_num⟩
private theorem case_38 : ∃ p : ℕ, p.Prime ∧ 38 ^ 2 < p ∧ p < (38 + 1) ^ 2 :=
  ⟨1447, by norm_num, by norm_num, by norm_num⟩
private theorem case_39 : ∃ p : ℕ, p.Prime ∧ 39 ^ 2 < p ∧ p < (39 + 1) ^ 2 :=
  ⟨1523, by norm_num, by norm_num, by norm_num⟩
private theorem case_40 : ∃ p : ℕ, p.Prime ∧ 40 ^ 2 < p ∧ p < (40 + 1) ^ 2 :=
  ⟨1601, by norm_num, by norm_num, by norm_num⟩
private theorem case_41 : ∃ p : ℕ, p.Prime ∧ 41 ^ 2 < p ∧ p < (41 + 1) ^ 2 :=
  ⟨1693, by norm_num, by norm_num, by norm_num⟩
private theorem case_42 : ∃ p : ℕ, p.Prime ∧ 42 ^ 2 < p ∧ p < (42 + 1) ^ 2 :=
  ⟨1777, by norm_num, by norm_num, by norm_num⟩
private theorem case_43 : ∃ p : ℕ, p.Prime ∧ 43 ^ 2 < p ∧ p < (43 + 1) ^ 2 :=
  ⟨1861, by norm_num, by norm_num, by norm_num⟩
private theorem case_44 : ∃ p : ℕ, p.Prime ∧ 44 ^ 2 < p ∧ p < (44 + 1) ^ 2 :=
  ⟨1949, by norm_num, by norm_num, by norm_num⟩
private theorem case_45 : ∃ p : ℕ, p.Prime ∧ 45 ^ 2 < p ∧ p < (45 + 1) ^ 2 :=
  ⟨2027, by norm_num, by norm_num, by norm_num⟩
private theorem case_46 : ∃ p : ℕ, p.Prime ∧ 46 ^ 2 < p ∧ p < (46 + 1) ^ 2 :=
  ⟨2129, by norm_num, by norm_num, by norm_num⟩
private theorem case_47 : ∃ p : ℕ, p.Prime ∧ 47 ^ 2 < p ∧ p < (47 + 1) ^ 2 :=
  ⟨2213, by norm_num, by norm_num, by norm_num⟩
private theorem case_48 : ∃ p : ℕ, p.Prime ∧ 48 ^ 2 < p ∧ p < (48 + 1) ^ 2 :=
  ⟨2309, by norm_num, by norm_num, by norm_num⟩
private theorem case_49 : ∃ p : ℕ, p.Prime ∧ 49 ^ 2 < p ∧ p < (49 + 1) ^ 2 :=
  ⟨2411, by norm_num, by norm_num, by norm_num⟩
private theorem case_50 : ∃ p : ℕ, p.Prime ∧ 50 ^ 2 < p ∧ p < (50 + 1) ^ 2 :=
  ⟨2503, by norm_num, by norm_num, by norm_num⟩
private theorem case_51 : ∃ p : ℕ, p.Prime ∧ 51 ^ 2 < p ∧ p < (51 + 1) ^ 2 :=
  ⟨2609, by norm_num, by norm_num, by norm_num⟩
private theorem case_52 : ∃ p : ℕ, p.Prime ∧ 52 ^ 2 < p ∧ p < (52 + 1) ^ 2 :=
  ⟨2707, by norm_num, by norm_num, by norm_num⟩
private theorem case_53 : ∃ p : ℕ, p.Prime ∧ 53 ^ 2 < p ∧ p < (53 + 1) ^ 2 :=
  ⟨2819, by norm_num, by norm_num, by norm_num⟩
private theorem case_54 : ∃ p : ℕ, p.Prime ∧ 54 ^ 2 < p ∧ p < (54 + 1) ^ 2 :=
  ⟨2917, by norm_num, by norm_num, by norm_num⟩
private theorem case_55 : ∃ p : ℕ, p.Prime ∧ 55 ^ 2 < p ∧ p < (55 + 1) ^ 2 :=
  ⟨3037, by norm_num, by norm_num, by norm_num⟩
private theorem case_56 : ∃ p : ℕ, p.Prime ∧ 56 ^ 2 < p ∧ p < (56 + 1) ^ 2 :=
  ⟨3137, by norm_num, by norm_num, by norm_num⟩
private theorem case_57 : ∃ p : ℕ, p.Prime ∧ 57 ^ 2 < p ∧ p < (57 + 1) ^ 2 :=
  ⟨3251, by norm_num, by norm_num, by norm_num⟩
private theorem case_58 : ∃ p : ℕ, p.Prime ∧ 58 ^ 2 < p ∧ p < (58 + 1) ^ 2 :=
  ⟨3371, by norm_num, by norm_num, by norm_num⟩
private theorem case_59 : ∃ p : ℕ, p.Prime ∧ 59 ^ 2 < p ∧ p < (59 + 1) ^ 2 :=
  ⟨3491, by norm_num, by norm_num, by norm_num⟩
private theorem case_60 : ∃ p : ℕ, p.Prime ∧ 60 ^ 2 < p ∧ p < (60 + 1) ^ 2 :=
  ⟨3607, by norm_num, by norm_num, by norm_num⟩
private theorem case_61 : ∃ p : ℕ, p.Prime ∧ 61 ^ 2 < p ∧ p < (61 + 1) ^ 2 :=
  ⟨3727, by norm_num, by norm_num, by norm_num⟩
private theorem case_62 : ∃ p : ℕ, p.Prime ∧ 62 ^ 2 < p ∧ p < (62 + 1) ^ 2 :=
  ⟨3847, by norm_num, by norm_num, by norm_num⟩
private theorem case_63 : ∃ p : ℕ, p.Prime ∧ 63 ^ 2 < p ∧ p < (63 + 1) ^ 2 :=
  ⟨3989, by norm_num, by norm_num, by norm_num⟩
private theorem case_64 : ∃ p : ℕ, p.Prime ∧ 64 ^ 2 < p ∧ p < (64 + 1) ^ 2 :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem case_65 : ∃ p : ℕ, p.Prime ∧ 65 ^ 2 < p ∧ p < (65 + 1) ^ 2 :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem case_66 : ∃ p : ℕ, p.Prime ∧ 66 ^ 2 < p ∧ p < (66 + 1) ^ 2 :=
  ⟨4357, by norm_num, by norm_num, by norm_num⟩
private theorem case_67 : ∃ p : ℕ, p.Prime ∧ 67 ^ 2 < p ∧ p < (67 + 1) ^ 2 :=
  ⟨4493, by norm_num, by norm_num, by norm_num⟩
private theorem case_68 : ∃ p : ℕ, p.Prime ∧ 68 ^ 2 < p ∧ p < (68 + 1) ^ 2 :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem case_69 : ∃ p : ℕ, p.Prime ∧ 69 ^ 2 < p ∧ p < (69 + 1) ^ 2 :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem case_70 : ∃ p : ℕ, p.Prime ∧ 70 ^ 2 < p ∧ p < (70 + 1) ^ 2 :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem case_71 : ∃ p : ℕ, p.Prime ∧ 71 ^ 2 < p ∧ p < (71 + 1) ^ 2 :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem case_72 : ∃ p : ℕ, p.Prime ∧ 72 ^ 2 < p ∧ p < (72 + 1) ^ 2 :=
  ⟨5189, by norm_num, by norm_num, by norm_num⟩
private theorem case_73 : ∃ p : ℕ, p.Prime ∧ 73 ^ 2 < p ∧ p < (73 + 1) ^ 2 :=
  ⟨5333, by norm_num, by norm_num, by norm_num⟩
private theorem case_74 : ∃ p : ℕ, p.Prime ∧ 74 ^ 2 < p ∧ p < (74 + 1) ^ 2 :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem case_75 : ∃ p : ℕ, p.Prime ∧ 75 ^ 2 < p ∧ p < (75 + 1) ^ 2 :=
  ⟨5639, by norm_num, by norm_num, by norm_num⟩
private theorem case_76 : ∃ p : ℕ, p.Prime ∧ 76 ^ 2 < p ∧ p < (76 + 1) ^ 2 :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem case_77 : ∃ p : ℕ, p.Prime ∧ 77 ^ 2 < p ∧ p < (77 + 1) ^ 2 :=
  ⟨5939, by norm_num, by norm_num, by norm_num⟩
private theorem case_78 : ∃ p : ℕ, p.Prime ∧ 78 ^ 2 < p ∧ p < (78 + 1) ^ 2 :=
  ⟨6089, by norm_num, by norm_num, by norm_num⟩
private theorem case_79 : ∃ p : ℕ, p.Prime ∧ 79 ^ 2 < p ∧ p < (79 + 1) ^ 2 :=
  ⟨6247, by norm_num, by norm_num, by norm_num⟩
private theorem case_80 : ∃ p : ℕ, p.Prime ∧ 80 ^ 2 < p ∧ p < (80 + 1) ^ 2 :=
  ⟨6421, by norm_num, by norm_num, by norm_num⟩
private theorem case_81 : ∃ p : ℕ, p.Prime ∧ 81 ^ 2 < p ∧ p < (81 + 1) ^ 2 :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem case_82 : ∃ p : ℕ, p.Prime ∧ 82 ^ 2 < p ∧ p < (82 + 1) ^ 2 :=
  ⟨6733, by norm_num, by norm_num, by norm_num⟩
private theorem case_83 : ∃ p : ℕ, p.Prime ∧ 83 ^ 2 < p ∧ p < (83 + 1) ^ 2 :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem case_84 : ∃ p : ℕ, p.Prime ∧ 84 ^ 2 < p ∧ p < (84 + 1) ^ 2 :=
  ⟨7057, by norm_num, by norm_num, by norm_num⟩
private theorem case_85 : ∃ p : ℕ, p.Prime ∧ 85 ^ 2 < p ∧ p < (85 + 1) ^ 2 :=
  ⟨7229, by norm_num, by norm_num, by norm_num⟩
private theorem case_86 : ∃ p : ℕ, p.Prime ∧ 86 ^ 2 < p ∧ p < (86 + 1) ^ 2 :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem case_87 : ∃ p : ℕ, p.Prime ∧ 87 ^ 2 < p ∧ p < (87 + 1) ^ 2 :=
  ⟨7573, by norm_num, by norm_num, by norm_num⟩
private theorem case_88 : ∃ p : ℕ, p.Prime ∧ 88 ^ 2 < p ∧ p < (88 + 1) ^ 2 :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem case_89 : ∃ p : ℕ, p.Prime ∧ 89 ^ 2 < p ∧ p < (89 + 1) ^ 2 :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem case_90 : ∃ p : ℕ, p.Prime ∧ 90 ^ 2 < p ∧ p < (90 + 1) ^ 2 :=
  ⟨8101, by norm_num, by norm_num, by norm_num⟩
private theorem case_91 : ∃ p : ℕ, p.Prime ∧ 91 ^ 2 < p ∧ p < (91 + 1) ^ 2 :=
  ⟨8287, by norm_num, by norm_num, by norm_num⟩
private theorem case_92 : ∃ p : ℕ, p.Prime ∧ 92 ^ 2 < p ∧ p < (92 + 1) ^ 2 :=
  ⟨8467, by norm_num, by norm_num, by norm_num⟩
private theorem case_93 : ∃ p : ℕ, p.Prime ∧ 93 ^ 2 < p ∧ p < (93 + 1) ^ 2 :=
  ⟨8663, by norm_num, by norm_num, by norm_num⟩
private theorem case_94 : ∃ p : ℕ, p.Prime ∧ 94 ^ 2 < p ∧ p < (94 + 1) ^ 2 :=
  ⟨8837, by norm_num, by norm_num, by norm_num⟩
private theorem case_95 : ∃ p : ℕ, p.Prime ∧ 95 ^ 2 < p ∧ p < (95 + 1) ^ 2 :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem case_96 : ∃ p : ℕ, p.Prime ∧ 96 ^ 2 < p ∧ p < (96 + 1) ^ 2 :=
  ⟨9221, by norm_num, by norm_num, by norm_num⟩
private theorem case_97 : ∃ p : ℕ, p.Prime ∧ 97 ^ 2 < p ∧ p < (97 + 1) ^ 2 :=
  ⟨9413, by norm_num, by norm_num, by norm_num⟩
private theorem case_98 : ∃ p : ℕ, p.Prime ∧ 98 ^ 2 < p ∧ p < (98 + 1) ^ 2 :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem case_99 : ∃ p : ℕ, p.Prime ∧ 99 ^ 2 < p ∧ p < (99 + 1) ^ 2 :=
  ⟨9803, by norm_num, by norm_num, by norm_num⟩
private theorem case_100 : ∃ p : ℕ, p.Prime ∧ 100 ^ 2 < p ∧ p < (100 + 1) ^ 2 :=
  ⟨10007, by norm_num, by norm_num, by norm_num⟩
private theorem case_101 : ∃ p : ℕ, p.Prime ∧ 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 :=
  ⟨10211, by norm_num, by norm_num, by norm_num⟩
private theorem case_102 : ∃ p : ℕ, p.Prime ∧ 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 :=
  ⟨10427, by norm_num, by norm_num, by norm_num⟩
private theorem case_103 : ∃ p : ℕ, p.Prime ∧ 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 :=
  ⟨10613, by norm_num, by norm_num, by norm_num⟩
private theorem case_104 : ∃ p : ℕ, p.Prime ∧ 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 :=
  ⟨10831, by norm_num, by norm_num, by norm_num⟩
private theorem case_105 : ∃ p : ℕ, p.Prime ∧ 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem case_106 : ∃ p : ℕ, p.Prime ∧ 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 :=
  ⟨11239, by norm_num, by norm_num, by norm_num⟩
private theorem case_107 : ∃ p : ℕ, p.Prime ∧ 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 :=
  ⟨11467, by norm_num, by norm_num, by norm_num⟩
private theorem case_108 : ∃ p : ℕ, p.Prime ∧ 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 :=
  ⟨11677, by norm_num, by norm_num, by norm_num⟩
private theorem case_109 : ∃ p : ℕ, p.Prime ∧ 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 :=
  ⟨11887, by norm_num, by norm_num, by norm_num⟩
private theorem case_110 : ∃ p : ℕ, p.Prime ∧ 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 :=
  ⟨12101, by norm_num, by norm_num, by norm_num⟩
private theorem case_111 : ∃ p : ℕ, p.Prime ∧ 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 :=
  ⟨12323, by norm_num, by norm_num, by norm_num⟩
private theorem case_112 : ∃ p : ℕ, p.Prime ∧ 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 :=
  ⟨12547, by norm_num, by norm_num, by norm_num⟩
private theorem case_113 : ∃ p : ℕ, p.Prime ∧ 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem case_114 : ∃ p : ℕ, p.Prime ∧ 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 :=
  ⟨13001, by norm_num, by norm_num, by norm_num⟩
private theorem case_115 : ∃ p : ℕ, p.Prime ∧ 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 :=
  ⟨13229, by norm_num, by norm_num, by norm_num⟩
private theorem case_116 : ∃ p : ℕ, p.Prime ∧ 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem case_117 : ∃ p : ℕ, p.Prime ∧ 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 :=
  ⟨13691, by norm_num, by norm_num, by norm_num⟩
private theorem case_118 : ∃ p : ℕ, p.Prime ∧ 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 :=
  ⟨13931, by norm_num, by norm_num, by norm_num⟩
private theorem case_119 : ∃ p : ℕ, p.Prime ∧ 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem case_120 : ∃ p : ℕ, p.Prime ∧ 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 :=
  ⟨14401, by norm_num, by norm_num, by norm_num⟩
private theorem case_121 : ∃ p : ℕ, p.Prime ∧ 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 :=
  ⟨14653, by norm_num, by norm_num, by norm_num⟩
private theorem case_122 : ∃ p : ℕ, p.Prime ∧ 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 :=
  ⟨14887, by norm_num, by norm_num, by norm_num⟩
private theorem case_123 : ∃ p : ℕ, p.Prime ∧ 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 :=
  ⟨15131, by norm_num, by norm_num, by norm_num⟩
private theorem case_124 : ∃ p : ℕ, p.Prime ∧ 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 :=
  ⟨15377, by norm_num, by norm_num, by norm_num⟩
private theorem case_125 : ∃ p : ℕ, p.Prime ∧ 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem case_126 : ∃ p : ℕ, p.Prime ∧ 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 :=
  ⟨15877, by norm_num, by norm_num, by norm_num⟩
private theorem case_127 : ∃ p : ℕ, p.Prime ∧ 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 :=
  ⟨16139, by norm_num, by norm_num, by norm_num⟩
private theorem case_128 : ∃ p : ℕ, p.Prime ∧ 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem case_129 : ∃ p : ℕ, p.Prime ∧ 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 :=
  ⟨16649, by norm_num, by norm_num, by norm_num⟩
private theorem case_130 : ∃ p : ℕ, p.Prime ∧ 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 :=
  ⟨16901, by norm_num, by norm_num, by norm_num⟩
private theorem case_131 : ∃ p : ℕ, p.Prime ∧ 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem case_132 : ∃ p : ℕ, p.Prime ∧ 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 :=
  ⟨17431, by norm_num, by norm_num, by norm_num⟩
private theorem case_133 : ∃ p : ℕ, p.Prime ∧ 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 :=
  ⟨17707, by norm_num, by norm_num, by norm_num⟩
private theorem case_134 : ∃ p : ℕ, p.Prime ∧ 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem case_135 : ∃ p : ℕ, p.Prime ∧ 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 :=
  ⟨18229, by norm_num, by norm_num, by norm_num⟩
private theorem case_136 : ∃ p : ℕ, p.Prime ∧ 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 :=
  ⟨18503, by norm_num, by norm_num, by norm_num⟩
private theorem case_137 : ∃ p : ℕ, p.Prime ∧ 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 :=
  ⟨18773, by norm_num, by norm_num, by norm_num⟩
private theorem case_138 : ∃ p : ℕ, p.Prime ∧ 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 :=
  ⟨19051, by norm_num, by norm_num, by norm_num⟩
private theorem case_139 : ∃ p : ℕ, p.Prime ∧ 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 :=
  ⟨19333, by norm_num, by norm_num, by norm_num⟩
private theorem case_140 : ∃ p : ℕ, p.Prime ∧ 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem case_141 : ∃ p : ℕ, p.Prime ∧ 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 :=
  ⟨19889, by norm_num, by norm_num, by norm_num⟩
private theorem case_142 : ∃ p : ℕ, p.Prime ∧ 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 :=
  ⟨20173, by norm_num, by norm_num, by norm_num⟩
private theorem case_143 : ∃ p : ℕ, p.Prime ∧ 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 :=
  ⟨20477, by norm_num, by norm_num, by norm_num⟩
private theorem case_144 : ∃ p : ℕ, p.Prime ∧ 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 :=
  ⟨20743, by norm_num, by norm_num, by norm_num⟩
private theorem case_145 : ∃ p : ℕ, p.Prime ∧ 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 :=
  ⟨21031, by norm_num, by norm_num, by norm_num⟩
private theorem case_146 : ∃ p : ℕ, p.Prime ∧ 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem case_147 : ∃ p : ℕ, p.Prime ∧ 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 :=
  ⟨21611, by norm_num, by norm_num, by norm_num⟩
private theorem case_148 : ∃ p : ℕ, p.Prime ∧ 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 :=
  ⟨21911, by norm_num, by norm_num, by norm_num⟩
private theorem case_149 : ∃ p : ℕ, p.Prime ∧ 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 :=
  ⟨22229, by norm_num, by norm_num, by norm_num⟩
private theorem case_150 : ∃ p : ℕ, p.Prime ∧ 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 :=
  ⟨22501, by norm_num, by norm_num, by norm_num⟩

private theorem block_1_25 (u : ℕ) (hlo : 1 ≤ u) (hhi : u ≤ 25) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25

private theorem block_26_50 (u : ℕ) (hlo : 26 ≤ u) (hhi : u ≤ 50) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50

private theorem block_51_75 (u : ℕ) (hlo : 51 ≤ u) (hhi : u ≤ 75) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75

private theorem block_76_100 (u : ℕ) (hlo : 76 ≤ u) (hhi : u ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100

private theorem block_101_125 (u : ℕ) (hlo : 101 ≤ u) (hhi : u ≤ 125) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_101
  · exact case_102
  · exact case_103
  · exact case_104
  · exact case_105
  · exact case_106
  · exact case_107
  · exact case_108
  · exact case_109
  · exact case_110
  · exact case_111
  · exact case_112
  · exact case_113
  · exact case_114
  · exact case_115
  · exact case_116
  · exact case_117
  · exact case_118
  · exact case_119
  · exact case_120
  · exact case_121
  · exact case_122
  · exact case_123
  · exact case_124
  · exact case_125

private theorem block_126_150 (u : ℕ) (hlo : 126 ≤ u) (hhi : u ≤ 150) :
    ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2 := by
  interval_cases u
  · exact case_126
  · exact case_127
  · exact case_128
  · exact case_129
  · exact case_130
  · exact case_131
  · exact case_132
  · exact case_133
  · exact case_134
  · exact case_135
  · exact case_136
  · exact case_137
  · exact case_138
  · exact case_139
  · exact case_140
  · exact case_141
  · exact case_142
  · exact case_143
  · exact case_144
  · exact case_145
  · exact case_146
  · exact case_147
  · exact case_148
  · exact case_149
  · exact case_150

def H1 : Prop := ∀ u : ℕ, 1 ≤ u → u ≤ 150 → ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2

def H2 : Prop := ∀ u : ℕ, 150 < u → u ≤ 7 * 10 ^ 13 → ∃ p : ℕ, p.Prime ∧ u ^ 2 < p ∧ p < (u + 1) ^ 2

theorem H1_holds : H1 := by
  intro u hlo hhi
  rcases Nat.lt_or_ge u 26 with h26 | h26
  · exact block_1_25 u hlo (Nat.lt_succ_iff.mp h26)
  rcases Nat.lt_or_ge u 51 with h51 | h51
  · exact block_26_50 u h26 (Nat.lt_succ_iff.mp h51)
  rcases Nat.lt_or_ge u 76 with h76 | h76
  · exact block_51_75 u h51 (Nat.lt_succ_iff.mp h76)
  rcases Nat.lt_or_ge u 101 with h101 | h101
  · exact block_76_100 u h76 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge u 126 with h126 | h126
  · exact block_101_125 u h101 (Nat.lt_succ_iff.mp h126)
  exact block_126_150 u h126 hhi

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_1_R2.H2 := by
  intro h1 h2 u hlo hhi
  by_cases hle : u ≤ 150
  · exact h1 u hlo hle
  · exact h2 u (by omega) hhi

end OMA.R_OeisA237720_conjecture_1_R2_H2_R1
