import OMAReductions.R_oeis_a331807_R1
import Mathlib

/-
  Every n with 24 ≤ n ≤ 173: if n is prime some b < n has n(n + b) + 1 prime.
  The leftover is every n > 173.
-/

namespace OMA.R_oeis_a331807_R1_H1_R1

private theorem exists_24 (hp : Nat.Prime 24) : ∃ b < 24, (24 * (24 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_25 (hp : Nat.Prime 25) : ∃ b < 25, (25 * (25 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_26 (hp : Nat.Prime 26) : ∃ b < 26, (26 * (26 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_27 (hp : Nat.Prime 27) : ∃ b < 27, (27 * (27 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_28 (hp : Nat.Prime 28) : ∃ b < 28, (28 * (28 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_29 (hp : Nat.Prime 29) : ∃ b < 29, (29 * (29 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_30 (hp : Nat.Prime 30) : ∃ b < 30, (30 * (30 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_31 (hp : Nat.Prime 31) : ∃ b < 31, (31 * (31 + b) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_32 (hp : Nat.Prime 32) : ∃ b < 32, (32 * (32 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ b < 33, (33 * (33 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ b < 34, (34 * (34 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ b < 35, (35 * (35 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ b < 36, (36 * (36 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ b < 37, (37 * (37 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ b < 38, (38 * (38 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ b < 39, (39 * (39 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ b < 40, (40 * (40 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ b < 41, (41 * (41 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ b < 42, (42 * (42 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ b < 43, (43 * (43 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ b < 44, (44 * (44 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ b < 45, (45 * (45 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ b < 46, (46 * (46 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ b < 47, (47 * (47 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ b < 48, (48 * (48 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ b < 49, (49 * (49 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ b < 50, (50 * (50 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ b < 51, (51 * (51 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ b < 52, (52 * (52 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ b < 53, (53 * (53 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ b < 54, (54 * (54 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ b < 55, (55 * (55 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ b < 56, (56 * (56 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ b < 57, (57 * (57 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ b < 58, (58 * (58 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ b < 59, (59 * (59 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ b < 60, (60 * (60 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ b < 61, (61 * (61 + b) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ b < 62, (62 * (62 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ b < 63, (63 * (63 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ b < 64, (64 * (64 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ b < 65, (65 * (65 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ b < 66, (66 * (66 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ b < 67, (67 * (67 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ b < 68, (68 * (68 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ b < 69, (69 * (69 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ b < 70, (70 * (70 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ b < 71, (71 * (71 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ b < 72, (72 * (72 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ b < 73, (73 * (73 + b) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ b < 74, (74 * (74 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ b < 75, (75 * (75 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ b < 76, (76 * (76 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ b < 77, (77 * (77 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ b < 78, (78 * (78 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ b < 79, (79 * (79 + b) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ b < 80, (80 * (80 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ b < 81, (81 * (81 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ b < 82, (82 * (82 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ b < 83, (83 * (83 + b) + 1).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ b < 84, (84 * (84 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ b < 85, (85 * (85 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ b < 86, (86 * (86 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ b < 87, (87 * (87 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ b < 88, (88 * (88 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ b < 89, (89 * (89 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ b < 90, (90 * (90 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ b < 91, (91 * (91 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ b < 92, (92 * (92 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ b < 93, (93 * (93 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ b < 94, (94 * (94 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ b < 95, (95 * (95 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ b < 96, (96 * (96 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ b < 97, (97 * (97 + b) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ b < 98, (98 * (98 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ b < 99, (99 * (99 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ b < 100, (100 * (100 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ b < 101, (101 * (101 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ b < 102, (102 * (102 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ b < 103, (103 * (103 + b) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ b < 104, (104 * (104 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ b < 105, (105 * (105 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ b < 106, (106 * (106 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ b < 107, (107 * (107 + b) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ b < 108, (108 * (108 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ b < 109, (109 * (109 + b) + 1).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ b < 110, (110 * (110 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ b < 111, (111 * (111 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ b < 112, (112 * (112 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ b < 113, (113 * (113 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ b < 114, (114 * (114 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ b < 115, (115 * (115 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ b < 116, (116 * (116 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ b < 117, (117 * (117 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ b < 118, (118 * (118 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ b < 119, (119 * (119 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ b < 120, (120 * (120 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ b < 121, (121 * (121 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ b < 122, (122 * (122 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ b < 123, (123 * (123 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ b < 124, (124 * (124 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ b < 125, (125 * (125 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ b < 126, (126 * (126 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ b < 127, (127 * (127 + b) + 1).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ b < 128, (128 * (128 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ b < 129, (129 * (129 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ b < 130, (130 * (130 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ b < 131, (131 * (131 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ b < 132, (132 * (132 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ b < 133, (133 * (133 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ b < 134, (134 * (134 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ b < 135, (135 * (135 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ b < 136, (136 * (136 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ b < 137, (137 * (137 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ b < 138, (138 * (138 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ b < 139, (139 * (139 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ b < 140, (140 * (140 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ b < 141, (141 * (141 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ b < 142, (142 * (142 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ b < 143, (143 * (143 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ b < 144, (144 * (144 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ b < 145, (145 * (145 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ b < 146, (146 * (146 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ b < 147, (147 * (147 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ b < 148, (148 * (148 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ b < 149, (149 * (149 + b) + 1).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ b < 150, (150 * (150 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ b < 151, (151 * (151 + b) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ b < 152, (152 * (152 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ b < 153, (153 * (153 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ b < 154, (154 * (154 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ b < 155, (155 * (155 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ b < 156, (156 * (156 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ b < 157, (157 * (157 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ b < 158, (158 * (158 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ b < 159, (159 * (159 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ b < 160, (160 * (160 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ b < 161, (161 * (161 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ b < 162, (162 * (162 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ b < 163, (163 * (163 + b) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ b < 164, (164 * (164 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ b < 165, (165 * (165 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ b < 166, (166 * (166 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ b < 167, (167 * (167 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ b < 168, (168 * (168 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ b < 169, (169 * (169 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ b < 170, (170 * (170 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ b < 171, (171 * (171 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ b < 172, (172 * (172 + b) + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ b < 173, (173 * (173 + b) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_block_24_43 (n : ℕ) (hlo : 24 ≤ n) (hhi : n ≤ 43) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_42 hp
  · exact exists_43 hp
private theorem exists_block_44_63 (n : ℕ) (hlo : 44 ≤ n) (hhi : n ≤ 63) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_62 hp
  · exact exists_63 hp
private theorem exists_block_64_83 (n : ℕ) (hlo : 64 ≤ n) (hhi : n ≤ 83) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_82 hp
  · exact exists_83 hp
private theorem exists_block_84_103 (n : ℕ) (hlo : 84 ≤ n) (hhi : n ≤ 103) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_102 hp
  · exact exists_103 hp
private theorem exists_block_104_123 (n : ℕ) (hlo : 104 ≤ n) (hhi : n ≤ 123) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_122 hp
  · exact exists_123 hp
private theorem exists_block_124_143 (n : ℕ) (hlo : 124 ≤ n) (hhi : n ≤ 143) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_142 hp
  · exact exists_143 hp
private theorem exists_block_144_163 (n : ℕ) (hlo : 144 ≤ n) (hhi : n ≤ 163) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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
  · exact exists_162 hp
  · exact exists_163 hp
private theorem exists_block_164_173 (n : ℕ) (hlo : 164 ≤ n) (hhi : n ≤ 173) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 23 < n) (hN : n ≤ 173) (hp : n.Prime) :
    ∃ b < n, (n * (n + b) + 1).Prime := by
  rcases Nat.lt_or_ge n 44 with h44 | h44
  · exact exists_block_24_43 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h44) hp
  rcases Nat.lt_or_ge n 64 with h64 | h64
  · exact exists_block_44_63 n h44 (Nat.lt_succ_iff.mp h64) hp
  rcases Nat.lt_or_ge n 84 with h84 | h84
  · exact exists_block_64_83 n h64 (Nat.lt_succ_iff.mp h84) hp
  rcases Nat.lt_or_ge n 104 with h104 | h104
  · exact exists_block_84_103 n h84 (Nat.lt_succ_iff.mp h104) hp
  rcases Nat.lt_or_ge n 124 with h124 | h124
  · exact exists_block_104_123 n h104 (Nat.lt_succ_iff.mp h124) hp
  rcases Nat.lt_or_ge n 144 with h144 | h144
  · exact exists_block_124_143 n h124 (Nat.lt_succ_iff.mp h144) hp
  rcases Nat.lt_or_ge n 164 with h164 | h164
  · exact exists_block_144_163 n h144 (Nat.lt_succ_iff.mp h164) hp
  exact exists_block_164_173 n h164 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n ≤ 173 → n.Prime → ∃ b < n, (n * (n + b) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 173 < n → n.Prime → ∃ b < n, (n * (n + b) + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a331807_R1.H1 := by
  intro h1 h2 n hl hp
  rcases Nat.lt_or_ge 173 n with h | h
  · exact h2 n h hp
  · exact h1 n hl h hp

end OMA.R_oeis_a331807_R1_H1_R1
