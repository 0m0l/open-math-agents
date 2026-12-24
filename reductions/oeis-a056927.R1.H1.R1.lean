import OMAReductions.R_oeis_a056927_R1
import Mathlib

/-
  Every even m with 64 ≤ m ≤ 213 has a prime strictly between m^2 and (m+1)^2.
  The leftover is every even m > 213.
-/

namespace OMA.R_oeis_a056927_R1_H1_R1

private theorem exists_64 (he : Even 64) : ∃ p : ℕ, 64 ^ 2 < p ∧ p < (64 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : Even 65) : ∃ p : ℕ, 65 ^ 2 < p ∧ p < (65 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_66 (he : Even 66) : ∃ p : ℕ, 66 ^ 2 < p ∧ p < (66 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : Even 67) : ∃ p : ℕ, 67 ^ 2 < p ∧ p < (67 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_68 (he : Even 68) : ∃ p : ℕ, 68 ^ 2 < p ∧ p < (68 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 (he : Even 69) : ∃ p : ℕ, 69 ^ 2 < p ∧ p < (69 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_70 (he : Even 70) : ∃ p : ℕ, 70 ^ 2 < p ∧ p < (70 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : Even 71) : ∃ p : ℕ, 71 ^ 2 < p ∧ p < (71 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_72 (he : Even 72) : ∃ p : ℕ, 72 ^ 2 < p ∧ p < (72 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : Even 73) : ∃ p : ℕ, 73 ^ 2 < p ∧ p < (73 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_74 (he : Even 74) : ∃ p : ℕ, 74 ^ 2 < p ∧ p < (74 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 (he : Even 75) : ∃ p : ℕ, 75 ^ 2 < p ∧ p < (75 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_76 (he : Even 76) : ∃ p : ℕ, 76 ^ 2 < p ∧ p < (76 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : Even 77) : ∃ p : ℕ, 77 ^ 2 < p ∧ p < (77 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_78 (he : Even 78) : ∃ p : ℕ, 78 ^ 2 < p ∧ p < (78 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (he : Even 79) : ∃ p : ℕ, 79 ^ 2 < p ∧ p < (79 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_80 (he : Even 80) : ∃ p : ℕ, 80 ^ 2 < p ∧ p < (80 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : Even 81) : ∃ p : ℕ, 81 ^ 2 < p ∧ p < (81 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_82 (he : Even 82) : ∃ p : ℕ, 82 ^ 2 < p ∧ p < (82 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : Even 83) : ∃ p : ℕ, 83 ^ 2 < p ∧ p < (83 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_84 (he : Even 84) : ∃ p : ℕ, 84 ^ 2 < p ∧ p < (84 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : Even 85) : ∃ p : ℕ, 85 ^ 2 < p ∧ p < (85 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_86 (he : Even 86) : ∃ p : ℕ, 86 ^ 2 < p ∧ p < (86 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 (he : Even 87) : ∃ p : ℕ, 87 ^ 2 < p ∧ p < (87 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_88 (he : Even 88) : ∃ p : ℕ, 88 ^ 2 < p ∧ p < (88 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : Even 89) : ∃ p : ℕ, 89 ^ 2 < p ∧ p < (89 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_90 (he : Even 90) : ∃ p : ℕ, 90 ^ 2 < p ∧ p < (90 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨8101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 (he : Even 91) : ∃ p : ℕ, 91 ^ 2 < p ∧ p < (91 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_92 (he : Even 92) : ∃ p : ℕ, 92 ^ 2 < p ∧ p < (92 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨8467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : Even 93) : ∃ p : ℕ, 93 ^ 2 < p ∧ p < (93 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_94 (he : Even 94) : ∃ p : ℕ, 94 ^ 2 < p ∧ p < (94 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨8837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : Even 95) : ∃ p : ℕ, 95 ^ 2 < p ∧ p < (95 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_96 (he : Even 96) : ∃ p : ℕ, 96 ^ 2 < p ∧ p < (96 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨9221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 (he : Even 97) : ∃ p : ℕ, 97 ^ 2 < p ∧ p < (97 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_98 (he : Even 98) : ∃ p : ℕ, 98 ^ 2 < p ∧ p < (98 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨9613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 (he : Even 99) : ∃ p : ℕ, 99 ^ 2 < p ∧ p < (99 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_100 (he : Even 100) : ∃ p : ℕ, 100 ^ 2 < p ∧ p < (100 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨10007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : Even 101) : ∃ p : ℕ, 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_102 (he : Even 102) : ∃ p : ℕ, 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨10427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : Even 103) : ∃ p : ℕ, 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_104 (he : Even 104) : ∃ p : ℕ, 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨10831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : Even 105) : ∃ p : ℕ, 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_106 (he : Even 106) : ∃ p : ℕ, 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨11239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : Even 107) : ∃ p : ℕ, 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_108 (he : Even 108) : ∃ p : ℕ, 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨11677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : Even 109) : ∃ p : ℕ, 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_110 (he : Even 110) : ∃ p : ℕ, 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨12101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : Even 111) : ∃ p : ℕ, 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_112 (he : Even 112) : ∃ p : ℕ, 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨12547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : Even 113) : ∃ p : ℕ, 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_114 (he : Even 114) : ∃ p : ℕ, 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨13001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 (he : Even 115) : ∃ p : ℕ, 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_116 (he : Even 116) : ∃ p : ℕ, 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨13457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 (he : Even 117) : ∃ p : ℕ, 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_118 (he : Even 118) : ∃ p : ℕ, 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨13931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : Even 119) : ∃ p : ℕ, 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_120 (he : Even 120) : ∃ p : ℕ, 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨14401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 (he : Even 121) : ∃ p : ℕ, 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_122 (he : Even 122) : ∃ p : ℕ, 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨14887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : Even 123) : ∃ p : ℕ, 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_124 (he : Even 124) : ∃ p : ℕ, 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨15377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : Even 125) : ∃ p : ℕ, 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_126 (he : Even 126) : ∃ p : ℕ, 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨15877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : Even 127) : ∃ p : ℕ, 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_128 (he : Even 128) : ∃ p : ℕ, 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨16411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 (he : Even 129) : ∃ p : ℕ, 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_130 (he : Even 130) : ∃ p : ℕ, 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨16901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : Even 131) : ∃ p : ℕ, 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_132 (he : Even 132) : ∃ p : ℕ, 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨17431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : Even 133) : ∃ p : ℕ, 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_134 (he : Even 134) : ∃ p : ℕ, 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 (he : Even 135) : ∃ p : ℕ, 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_136 (he : Even 136) : ∃ p : ℕ, 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨18503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : Even 137) : ∃ p : ℕ, 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_138 (he : Even 138) : ∃ p : ℕ, 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨19051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 (he : Even 139) : ∃ p : ℕ, 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_140 (he : Even 140) : ∃ p : ℕ, 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨19603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 (he : Even 141) : ∃ p : ℕ, 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_142 (he : Even 142) : ∃ p : ℕ, 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨20173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : Even 143) : ∃ p : ℕ, 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_144 (he : Even 144) : ∃ p : ℕ, 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨20743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : Even 145) : ∃ p : ℕ, 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_146 (he : Even 146) : ∃ p : ℕ, 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨21317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 (he : Even 147) : ∃ p : ℕ, 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_148 (he : Even 148) : ∃ p : ℕ, 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨21911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : Even 149) : ∃ p : ℕ, 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_150 (he : Even 150) : ∃ p : ℕ, 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨22501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : Even 151) : ∃ p : ℕ, 151 ^ 2 < p ∧ p < (151 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_152 (he : Even 152) : ∃ p : ℕ, 152 ^ 2 < p ∧ p < (152 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨23117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : Even 153) : ∃ p : ℕ, 153 ^ 2 < p ∧ p < (153 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_154 (he : Even 154) : ∃ p : ℕ, 154 ^ 2 < p ∧ p < (154 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨23719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : Even 155) : ∃ p : ℕ, 155 ^ 2 < p ∧ p < (155 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_156 (he : Even 156) : ∃ p : ℕ, 156 ^ 2 < p ∧ p < (156 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨24337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 (he : Even 157) : ∃ p : ℕ, 157 ^ 2 < p ∧ p < (157 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_158 (he : Even 158) : ∃ p : ℕ, 158 ^ 2 < p ∧ p < (158 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨24967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 (he : Even 159) : ∃ p : ℕ, 159 ^ 2 < p ∧ p < (159 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_160 (he : Even 160) : ∃ p : ℕ, 160 ^ 2 < p ∧ p < (160 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨25601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : Even 161) : ∃ p : ℕ, 161 ^ 2 < p ∧ p < (161 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_162 (he : Even 162) : ∃ p : ℕ, 162 ^ 2 < p ∧ p < (162 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨26249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : Even 163) : ∃ p : ℕ, 163 ^ 2 < p ∧ p < (163 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_164 (he : Even 164) : ∃ p : ℕ, 164 ^ 2 < p ∧ p < (164 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨26903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : Even 165) : ∃ p : ℕ, 165 ^ 2 < p ∧ p < (165 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_166 (he : Even 166) : ∃ p : ℕ, 166 ^ 2 < p ∧ p < (166 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨27581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : Even 167) : ∃ p : ℕ, 167 ^ 2 < p ∧ p < (167 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_168 (he : Even 168) : ∃ p : ℕ, 168 ^ 2 < p ∧ p < (168 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨28229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 (he : Even 169) : ∃ p : ℕ, 169 ^ 2 < p ∧ p < (169 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_170 (he : Even 170) : ∃ p : ℕ, 170 ^ 2 < p ∧ p < (170 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨28901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : Even 171) : ∃ p : ℕ, 171 ^ 2 < p ∧ p < (171 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_172 (he : Even 172) : ∃ p : ℕ, 172 ^ 2 < p ∧ p < (172 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨29587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : Even 173) : ∃ p : ℕ, 173 ^ 2 < p ∧ p < (173 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_174 (he : Even 174) : ∃ p : ℕ, 174 ^ 2 < p ∧ p < (174 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨30293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 (he : Even 175) : ∃ p : ℕ, 175 ^ 2 < p ∧ p < (175 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_176 (he : Even 176) : ∃ p : ℕ, 176 ^ 2 < p ∧ p < (176 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨30977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 (he : Even 177) : ∃ p : ℕ, 177 ^ 2 < p ∧ p < (177 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_178 (he : Even 178) : ∃ p : ℕ, 178 ^ 2 < p ∧ p < (178 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨31687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : Even 179) : ∃ p : ℕ, 179 ^ 2 < p ∧ p < (179 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_180 (he : Even 180) : ∃ p : ℕ, 180 ^ 2 < p ∧ p < (180 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨32401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 (he : Even 181) : ∃ p : ℕ, 181 ^ 2 < p ∧ p < (181 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_182 (he : Even 182) : ∃ p : ℕ, 182 ^ 2 < p ∧ p < (182 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨33149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : Even 183) : ∃ p : ℕ, 183 ^ 2 < p ∧ p < (183 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_184 (he : Even 184) : ∃ p : ℕ, 184 ^ 2 < p ∧ p < (184 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨33857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : Even 185) : ∃ p : ℕ, 185 ^ 2 < p ∧ p < (185 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_186 (he : Even 186) : ∃ p : ℕ, 186 ^ 2 < p ∧ p < (186 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨34603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 (he : Even 187) : ∃ p : ℕ, 187 ^ 2 < p ∧ p < (187 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_188 (he : Even 188) : ∃ p : ℕ, 188 ^ 2 < p ∧ p < (188 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨35353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : Even 189) : ∃ p : ℕ, 189 ^ 2 < p ∧ p < (189 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_190 (he : Even 190) : ∃ p : ℕ, 190 ^ 2 < p ∧ p < (190 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨36107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : Even 191) : ∃ p : ℕ, 191 ^ 2 < p ∧ p < (191 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_192 (he : Even 192) : ∃ p : ℕ, 192 ^ 2 < p ∧ p < (192 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨36871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : Even 193) : ∃ p : ℕ, 193 ^ 2 < p ∧ p < (193 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_194 (he : Even 194) : ∃ p : ℕ, 194 ^ 2 < p ∧ p < (194 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨37643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 (he : Even 195) : ∃ p : ℕ, 195 ^ 2 < p ∧ p < (195 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_196 (he : Even 196) : ∃ p : ℕ, 196 ^ 2 < p ∧ p < (196 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨38431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : Even 197) : ∃ p : ℕ, 197 ^ 2 < p ∧ p < (197 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_198 (he : Even 198) : ∃ p : ℕ, 198 ^ 2 < p ∧ p < (198 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨39209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 (he : Even 199) : ∃ p : ℕ, 199 ^ 2 < p ∧ p < (199 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_200 (he : Even 200) : ∃ p : ℕ, 200 ^ 2 < p ∧ p < (200 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨40009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 (he : Even 201) : ∃ p : ℕ, 201 ^ 2 < p ∧ p < (201 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_202 (he : Even 202) : ∃ p : ℕ, 202 ^ 2 < p ∧ p < (202 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨40813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) : ∃ p : ℕ, 203 ^ 2 < p ∧ p < (203 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_204 (he : Even 204) : ∃ p : ℕ, 204 ^ 2 < p ∧ p < (204 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨41617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) : ∃ p : ℕ, 205 ^ 2 < p ∧ p < (205 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_206 (he : Even 206) : ∃ p : ℕ, 206 ^ 2 < p ∧ p < (206 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨42437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) : ∃ p : ℕ, 207 ^ 2 < p ∧ p < (207 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_208 (he : Even 208) : ∃ p : ℕ, 208 ^ 2 < p ∧ p < (208 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨43271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) : ∃ p : ℕ, 209 ^ 2 < p ∧ p < (209 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_210 (he : Even 210) : ∃ p : ℕ, 210 ^ 2 < p ∧ p < (210 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨44101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) : ∃ p : ℕ, 211 ^ 2 < p ∧ p < (211 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_212 (he : Even 212) : ∃ p : ℕ, 212 ^ 2 < p ∧ p < (212 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨44953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) : ∃ p : ℕ, 213 ^ 2 < p ∧ p < (213 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_block_64_83 (m : ℕ) (hlo : 64 ≤ m) (hhi : m ≤ 83) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
private theorem exists_block_84_103 (m : ℕ) (hlo : 84 ≤ m) (hhi : m ≤ 103) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
private theorem exists_block_104_123 (m : ℕ) (hlo : 104 ≤ m) (hhi : m ≤ 123) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
private theorem exists_block_124_143 (m : ℕ) (hlo : 124 ≤ m) (hhi : m ≤ 143) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
private theorem exists_block_144_163 (m : ℕ) (hlo : 144 ≤ m) (hhi : m ≤ 163) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_154 he
  · exact exists_155 he
  · exact exists_156 he
  · exact exists_157 he
  · exact exists_158 he
  · exact exists_159 he
  · exact exists_160 he
  · exact exists_161 he
  · exact exists_162 he
  · exact exists_163 he
private theorem exists_block_164_183 (m : ℕ) (hlo : 164 ≤ m) (hhi : m ≤ 183) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_164 he
  · exact exists_165 he
  · exact exists_166 he
  · exact exists_167 he
  · exact exists_168 he
  · exact exists_169 he
  · exact exists_170 he
  · exact exists_171 he
  · exact exists_172 he
  · exact exists_173 he
  · exact exists_174 he
  · exact exists_175 he
  · exact exists_176 he
  · exact exists_177 he
  · exact exists_178 he
  · exact exists_179 he
  · exact exists_180 he
  · exact exists_181 he
  · exact exists_182 he
  · exact exists_183 he
private theorem exists_block_184_203 (m : ℕ) (hlo : 184 ≤ m) (hhi : m ≤ 203) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_184 he
  · exact exists_185 he
  · exact exists_186 he
  · exact exists_187 he
  · exact exists_188 he
  · exact exists_189 he
  · exact exists_190 he
  · exact exists_191 he
  · exact exists_192 he
  · exact exists_193 he
  · exact exists_194 he
  · exact exists_195 he
  · exact exists_196 he
  · exact exists_197 he
  · exact exists_198 he
  · exact exists_199 he
  · exact exists_200 he
  · exact exists_201 he
  · exact exists_202 he
  · exact exists_203 he
private theorem exists_block_204_213 (m : ℕ) (hlo : 204 ≤ m) (hhi : m ≤ 213) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_204 he
  · exact exists_205 he
  · exact exists_206 he
  · exact exists_207 he
  · exact exists_208 he
  · exact exists_209 he
  · exact exists_210 he
  · exact exists_211 he
  · exact exists_212 he
  · exact exists_213 he

private theorem exists_of_range (m : ℕ) (hn : 63 < m) (hN : m ≤ 213) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge m 84 with h84 | h84
  · exact exists_block_64_83 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h84) he
  rcases Nat.lt_or_ge m 104 with h104 | h104
  · exact exists_block_84_103 m h84 (Nat.lt_succ_iff.mp h104) he
  rcases Nat.lt_or_ge m 124 with h124 | h124
  · exact exists_block_104_123 m h104 (Nat.lt_succ_iff.mp h124) he
  rcases Nat.lt_or_ge m 144 with h144 | h144
  · exact exists_block_124_143 m h124 (Nat.lt_succ_iff.mp h144) he
  rcases Nat.lt_or_ge m 164 with h164 | h164
  · exact exists_block_144_163 m h144 (Nat.lt_succ_iff.mp h164) he
  rcases Nat.lt_or_ge m 184 with h184 | h184
  · exact exists_block_164_183 m h164 (Nat.lt_succ_iff.mp h184) he
  rcases Nat.lt_or_ge m 204 with h204 | h204
  · exact exists_block_184_203 m h184 (Nat.lt_succ_iff.mp h204) he
  exact exists_block_204_213 m h204 hN he

def H1 : Prop :=
  ∀ m : ℕ, 64 ≤ m → m ≤ 213 → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 213 < m → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1.H1 := by
  intro h1 h2 m hm he
  rcases Nat.lt_or_ge 213 m with h | h
  · exact h2 m h he
  · exact h1 m hm h he

end OMA.R_oeis_a056927_R1_H1_R1
