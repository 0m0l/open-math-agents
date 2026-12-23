import OMAReductions.R_oeis_a056927_R1
import Mathlib

/-
  Every odd m with 64 ≤ m ≤ 213 has a prime strictly between m^2 and (m+1)^2.
  The leftover is every odd m > 213.
-/

namespace OMA.R_oeis_a056927_R1_H2_R1

private theorem exists_64 (ho : Odd 64) : ∃ p : ℕ, 64 ^ 2 < p ∧ p < (64 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_65 (ho : Odd 65) : ∃ p : ℕ, 65 ^ 2 < p ∧ p < (65 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 (ho : Odd 66) : ∃ p : ℕ, 66 ^ 2 < p ∧ p < (66 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_67 (ho : Odd 67) : ∃ p : ℕ, 67 ^ 2 < p ∧ p < (67 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 (ho : Odd 68) : ∃ p : ℕ, 68 ^ 2 < p ∧ p < (68 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_69 (ho : Odd 69) : ∃ p : ℕ, 69 ^ 2 < p ∧ p < (69 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 (ho : Odd 70) : ∃ p : ℕ, 70 ^ 2 < p ∧ p < (70 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_71 (ho : Odd 71) : ∃ p : ℕ, 71 ^ 2 < p ∧ p < (71 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 (ho : Odd 72) : ∃ p : ℕ, 72 ^ 2 < p ∧ p < (72 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_73 (ho : Odd 73) : ∃ p : ℕ, 73 ^ 2 < p ∧ p < (73 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 (ho : Odd 74) : ∃ p : ℕ, 74 ^ 2 < p ∧ p < (74 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_75 (ho : Odd 75) : ∃ p : ℕ, 75 ^ 2 < p ∧ p < (75 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 (ho : Odd 76) : ∃ p : ℕ, 76 ^ 2 < p ∧ p < (76 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_77 (ho : Odd 77) : ∃ p : ℕ, 77 ^ 2 < p ∧ p < (77 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨5939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 (ho : Odd 78) : ∃ p : ℕ, 78 ^ 2 < p ∧ p < (78 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_79 (ho : Odd 79) : ∃ p : ℕ, 79 ^ 2 < p ∧ p < (79 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 (ho : Odd 80) : ∃ p : ℕ, 80 ^ 2 < p ∧ p < (80 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_81 (ho : Odd 81) : ∃ p : ℕ, 81 ^ 2 < p ∧ p < (81 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 (ho : Odd 82) : ∃ p : ℕ, 82 ^ 2 < p ∧ p < (82 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_83 (ho : Odd 83) : ∃ p : ℕ, 83 ^ 2 < p ∧ p < (83 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨6899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 (ho : Odd 84) : ∃ p : ℕ, 84 ^ 2 < p ∧ p < (84 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_85 (ho : Odd 85) : ∃ p : ℕ, 85 ^ 2 < p ∧ p < (85 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 (ho : Odd 86) : ∃ p : ℕ, 86 ^ 2 < p ∧ p < (86 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_87 (ho : Odd 87) : ∃ p : ℕ, 87 ^ 2 < p ∧ p < (87 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 (ho : Odd 88) : ∃ p : ℕ, 88 ^ 2 < p ∧ p < (88 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_89 (ho : Odd 89) : ∃ p : ℕ, 89 ^ 2 < p ∧ p < (89 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨7927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 (ho : Odd 90) : ∃ p : ℕ, 90 ^ 2 < p ∧ p < (90 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_91 (ho : Odd 91) : ∃ p : ℕ, 91 ^ 2 < p ∧ p < (91 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨8287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 (ho : Odd 92) : ∃ p : ℕ, 92 ^ 2 < p ∧ p < (92 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_93 (ho : Odd 93) : ∃ p : ℕ, 93 ^ 2 < p ∧ p < (93 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨8663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 (ho : Odd 94) : ∃ p : ℕ, 94 ^ 2 < p ∧ p < (94 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_95 (ho : Odd 95) : ∃ p : ℕ, 95 ^ 2 < p ∧ p < (95 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨9029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 (ho : Odd 96) : ∃ p : ℕ, 96 ^ 2 < p ∧ p < (96 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_97 (ho : Odd 97) : ∃ p : ℕ, 97 ^ 2 < p ∧ p < (97 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨9413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 (ho : Odd 98) : ∃ p : ℕ, 98 ^ 2 < p ∧ p < (98 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_99 (ho : Odd 99) : ∃ p : ℕ, 99 ^ 2 < p ∧ p < (99 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨9803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 (ho : Odd 100) : ∃ p : ℕ, 100 ^ 2 < p ∧ p < (100 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_101 (ho : Odd 101) : ∃ p : ℕ, 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨10211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (ho : Odd 102) : ∃ p : ℕ, 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_103 (ho : Odd 103) : ∃ p : ℕ, 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨10613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (ho : Odd 104) : ∃ p : ℕ, 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_105 (ho : Odd 105) : ∃ p : ℕ, 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 (ho : Odd 106) : ∃ p : ℕ, 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_107 (ho : Odd 107) : ∃ p : ℕ, 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨11467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (ho : Odd 108) : ∃ p : ℕ, 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_109 (ho : Odd 109) : ∃ p : ℕ, 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨11887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (ho : Odd 110) : ∃ p : ℕ, 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_111 (ho : Odd 111) : ∃ p : ℕ, 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨12323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 (ho : Odd 112) : ∃ p : ℕ, 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_113 (ho : Odd 113) : ∃ p : ℕ, 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨12781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (ho : Odd 114) : ∃ p : ℕ, 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_115 (ho : Odd 115) : ∃ p : ℕ, 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨13229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 (ho : Odd 116) : ∃ p : ℕ, 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_117 (ho : Odd 117) : ∃ p : ℕ, 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨13691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 (ho : Odd 118) : ∃ p : ℕ, 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_119 (ho : Odd 119) : ∃ p : ℕ, 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨14173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 (ho : Odd 120) : ∃ p : ℕ, 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_121 (ho : Odd 121) : ∃ p : ℕ, 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨14653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 (ho : Odd 122) : ∃ p : ℕ, 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_123 (ho : Odd 123) : ∃ p : ℕ, 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨15131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 (ho : Odd 124) : ∃ p : ℕ, 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_125 (ho : Odd 125) : ∃ p : ℕ, 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨15629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 (ho : Odd 126) : ∃ p : ℕ, 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_127 (ho : Odd 127) : ∃ p : ℕ, 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨16139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (ho : Odd 128) : ∃ p : ℕ, 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_129 (ho : Odd 129) : ∃ p : ℕ, 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨16649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 (ho : Odd 130) : ∃ p : ℕ, 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_131 (ho : Odd 131) : ∃ p : ℕ, 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨17167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (ho : Odd 132) : ∃ p : ℕ, 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_133 (ho : Odd 133) : ∃ p : ℕ, 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨17707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 (ho : Odd 134) : ∃ p : ℕ, 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_135 (ho : Odd 135) : ∃ p : ℕ, 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨18229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 (ho : Odd 136) : ∃ p : ℕ, 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_137 (ho : Odd 137) : ∃ p : ℕ, 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨18773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (ho : Odd 138) : ∃ p : ℕ, 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_139 (ho : Odd 139) : ∃ p : ℕ, 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨19333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (ho : Odd 140) : ∃ p : ℕ, 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_141 (ho : Odd 141) : ∃ p : ℕ, 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨19889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 (ho : Odd 142) : ∃ p : ℕ, 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_143 (ho : Odd 143) : ∃ p : ℕ, 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨20477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 (ho : Odd 144) : ∃ p : ℕ, 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_145 (ho : Odd 145) : ∃ p : ℕ, 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨21031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 (ho : Odd 146) : ∃ p : ℕ, 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_147 (ho : Odd 147) : ∃ p : ℕ, 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨21611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 (ho : Odd 148) : ∃ p : ℕ, 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_149 (ho : Odd 149) : ∃ p : ℕ, 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨22229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (ho : Odd 150) : ∃ p : ℕ, 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_151 (ho : Odd 151) : ∃ p : ℕ, 151 ^ 2 < p ∧ p < (151 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (ho : Odd 152) : ∃ p : ℕ, 152 ^ 2 < p ∧ p < (152 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_153 (ho : Odd 153) : ∃ p : ℕ, 153 ^ 2 < p ∧ p < (153 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨23417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 (ho : Odd 154) : ∃ p : ℕ, 154 ^ 2 < p ∧ p < (154 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_155 (ho : Odd 155) : ∃ p : ℕ, 155 ^ 2 < p ∧ p < (155 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨24029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 (ho : Odd 156) : ∃ p : ℕ, 156 ^ 2 < p ∧ p < (156 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_157 (ho : Odd 157) : ∃ p : ℕ, 157 ^ 2 < p ∧ p < (157 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨24659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (ho : Odd 158) : ∃ p : ℕ, 158 ^ 2 < p ∧ p < (158 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_159 (ho : Odd 159) : ∃ p : ℕ, 159 ^ 2 < p ∧ p < (159 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨25301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 (ho : Odd 160) : ∃ p : ℕ, 160 ^ 2 < p ∧ p < (160 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_161 (ho : Odd 161) : ∃ p : ℕ, 161 ^ 2 < p ∧ p < (161 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨25931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 (ho : Odd 162) : ∃ p : ℕ, 162 ^ 2 < p ∧ p < (162 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_163 (ho : Odd 163) : ∃ p : ℕ, 163 ^ 2 < p ∧ p < (163 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨26573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (ho : Odd 164) : ∃ p : ℕ, 164 ^ 2 < p ∧ p < (164 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_165 (ho : Odd 165) : ∃ p : ℕ, 165 ^ 2 < p ∧ p < (165 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨27239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) : ∃ p : ℕ, 166 ^ 2 < p ∧ p < (166 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_167 (ho : Odd 167) : ∃ p : ℕ, 167 ^ 2 < p ∧ p < (167 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨27893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (ho : Odd 168) : ∃ p : ℕ, 168 ^ 2 < p ∧ p < (168 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_169 (ho : Odd 169) : ∃ p : ℕ, 169 ^ 2 < p ∧ p < (169 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨28571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) : ∃ p : ℕ, 170 ^ 2 < p ∧ p < (170 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_171 (ho : Odd 171) : ∃ p : ℕ, 171 ^ 2 < p ∧ p < (171 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨29243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) : ∃ p : ℕ, 172 ^ 2 < p ∧ p < (172 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_173 (ho : Odd 173) : ∃ p : ℕ, 173 ^ 2 < p ∧ p < (173 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨29947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (ho : Odd 174) : ∃ p : ℕ, 174 ^ 2 < p ∧ p < (174 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_175 (ho : Odd 175) : ∃ p : ℕ, 175 ^ 2 < p ∧ p < (175 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨30631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) : ∃ p : ℕ, 176 ^ 2 < p ∧ p < (176 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_177 (ho : Odd 177) : ∃ p : ℕ, 177 ^ 2 < p ∧ p < (177 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨31333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 (ho : Odd 178) : ∃ p : ℕ, 178 ^ 2 < p ∧ p < (178 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_179 (ho : Odd 179) : ∃ p : ℕ, 179 ^ 2 < p ∧ p < (179 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨32051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (ho : Odd 180) : ∃ p : ℕ, 180 ^ 2 < p ∧ p < (180 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_181 (ho : Odd 181) : ∃ p : ℕ, 181 ^ 2 < p ∧ p < (181 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨32771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (ho : Odd 182) : ∃ p : ℕ, 182 ^ 2 < p ∧ p < (182 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_183 (ho : Odd 183) : ∃ p : ℕ, 183 ^ 2 < p ∧ p < (183 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨33493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) : ∃ p : ℕ, 184 ^ 2 < p ∧ p < (184 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_185 (ho : Odd 185) : ∃ p : ℕ, 185 ^ 2 < p ∧ p < (185 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨34231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 (ho : Odd 186) : ∃ p : ℕ, 186 ^ 2 < p ∧ p < (186 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_187 (ho : Odd 187) : ∃ p : ℕ, 187 ^ 2 < p ∧ p < (187 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨34981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) : ∃ p : ℕ, 188 ^ 2 < p ∧ p < (188 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_189 (ho : Odd 189) : ∃ p : ℕ, 189 ^ 2 < p ∧ p < (189 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨35729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) : ∃ p : ℕ, 190 ^ 2 < p ∧ p < (190 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_191 (ho : Odd 191) : ∃ p : ℕ, 191 ^ 2 < p ∧ p < (191 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨36493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (ho : Odd 192) : ∃ p : ℕ, 192 ^ 2 < p ∧ p < (192 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_193 (ho : Odd 193) : ∃ p : ℕ, 193 ^ 2 < p ∧ p < (193 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨37253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (ho : Odd 194) : ∃ p : ℕ, 194 ^ 2 < p ∧ p < (194 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_195 (ho : Odd 195) : ∃ p : ℕ, 195 ^ 2 < p ∧ p < (195 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨38039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) : ∃ p : ℕ, 196 ^ 2 < p ∧ p < (196 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_197 (ho : Odd 197) : ∃ p : ℕ, 197 ^ 2 < p ∧ p < (197 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨38821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (ho : Odd 198) : ∃ p : ℕ, 198 ^ 2 < p ∧ p < (198 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_199 (ho : Odd 199) : ∃ p : ℕ, 199 ^ 2 < p ∧ p < (199 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨39607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (ho : Odd 200) : ∃ p : ℕ, 200 ^ 2 < p ∧ p < (200 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_201 (ho : Odd 201) : ∃ p : ℕ, 201 ^ 2 < p ∧ p < (201 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨40423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) : ∃ p : ℕ, 202 ^ 2 < p ∧ p < (202 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_203 (ho : Odd 203) : ∃ p : ℕ, 203 ^ 2 < p ∧ p < (203 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨41213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) : ∃ p : ℕ, 204 ^ 2 < p ∧ p < (204 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_205 (ho : Odd 205) : ∃ p : ℕ, 205 ^ 2 < p ∧ p < (205 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨42043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) : ∃ p : ℕ, 206 ^ 2 < p ∧ p < (206 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_207 (ho : Odd 207) : ∃ p : ℕ, 207 ^ 2 < p ∧ p < (207 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨42853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) : ∃ p : ℕ, 208 ^ 2 < p ∧ p < (208 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_209 (ho : Odd 209) : ∃ p : ℕ, 209 ^ 2 < p ∧ p < (209 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨43691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) : ∃ p : ℕ, 210 ^ 2 < p ∧ p < (210 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_211 (ho : Odd 211) : ∃ p : ℕ, 211 ^ 2 < p ∧ p < (211 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨44531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) : ∃ p : ℕ, 212 ^ 2 < p ∧ p < (212 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_213 (ho : Odd 213) : ∃ p : ℕ, 213 ^ 2 < p ∧ p < (213 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨45377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_64_83 (m : ℕ) (hlo : 64 ≤ m) (hhi : m ≤ 83) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_82 ho
  · exact exists_83 ho
private theorem exists_block_84_103 (m : ℕ) (hlo : 84 ≤ m) (hhi : m ≤ 103) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_102 ho
  · exact exists_103 ho
private theorem exists_block_104_123 (m : ℕ) (hlo : 104 ≤ m) (hhi : m ≤ 123) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_122 ho
  · exact exists_123 ho
private theorem exists_block_124_143 (m : ℕ) (hlo : 124 ≤ m) (hhi : m ≤ 143) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_142 ho
  · exact exists_143 ho
private theorem exists_block_144_163 (m : ℕ) (hlo : 144 ≤ m) (hhi : m ≤ 163) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_144 ho
  · exact exists_145 ho
  · exact exists_146 ho
  · exact exists_147 ho
  · exact exists_148 ho
  · exact exists_149 ho
  · exact exists_150 ho
  · exact exists_151 ho
  · exact exists_152 ho
  · exact exists_153 ho
  · exact exists_154 ho
  · exact exists_155 ho
  · exact exists_156 ho
  · exact exists_157 ho
  · exact exists_158 ho
  · exact exists_159 ho
  · exact exists_160 ho
  · exact exists_161 ho
  · exact exists_162 ho
  · exact exists_163 ho
private theorem exists_block_164_183 (m : ℕ) (hlo : 164 ≤ m) (hhi : m ≤ 183) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_164 ho
  · exact exists_165 ho
  · exact exists_166 ho
  · exact exists_167 ho
  · exact exists_168 ho
  · exact exists_169 ho
  · exact exists_170 ho
  · exact exists_171 ho
  · exact exists_172 ho
  · exact exists_173 ho
  · exact exists_174 ho
  · exact exists_175 ho
  · exact exists_176 ho
  · exact exists_177 ho
  · exact exists_178 ho
  · exact exists_179 ho
  · exact exists_180 ho
  · exact exists_181 ho
  · exact exists_182 ho
  · exact exists_183 ho
private theorem exists_block_184_203 (m : ℕ) (hlo : 184 ≤ m) (hhi : m ≤ 203) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_184 ho
  · exact exists_185 ho
  · exact exists_186 ho
  · exact exists_187 ho
  · exact exists_188 ho
  · exact exists_189 ho
  · exact exists_190 ho
  · exact exists_191 ho
  · exact exists_192 ho
  · exact exists_193 ho
  · exact exists_194 ho
  · exact exists_195 ho
  · exact exists_196 ho
  · exact exists_197 ho
  · exact exists_198 ho
  · exact exists_199 ho
  · exact exists_200 ho
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
private theorem exists_block_204_213 (m : ℕ) (hlo : 204 ≤ m) (hhi : m ≤ 213) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_204 ho
  · exact exists_205 ho
  · exact exists_206 ho
  · exact exists_207 ho
  · exact exists_208 ho
  · exact exists_209 ho
  · exact exists_210 ho
  · exact exists_211 ho
  · exact exists_212 ho
  · exact exists_213 ho

private theorem exists_of_range (m : ℕ) (hn : 63 < m) (hN : m ≤ 213) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge m 84 with h84 | h84
  · exact exists_block_64_83 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h84) ho
  rcases Nat.lt_or_ge m 104 with h104 | h104
  · exact exists_block_84_103 m h84 (Nat.lt_succ_iff.mp h104) ho
  rcases Nat.lt_or_ge m 124 with h124 | h124
  · exact exists_block_104_123 m h104 (Nat.lt_succ_iff.mp h124) ho
  rcases Nat.lt_or_ge m 144 with h144 | h144
  · exact exists_block_124_143 m h124 (Nat.lt_succ_iff.mp h144) ho
  rcases Nat.lt_or_ge m 164 with h164 | h164
  · exact exists_block_144_163 m h144 (Nat.lt_succ_iff.mp h164) ho
  rcases Nat.lt_or_ge m 184 with h184 | h184
  · exact exists_block_164_183 m h164 (Nat.lt_succ_iff.mp h184) ho
  rcases Nat.lt_or_ge m 204 with h204 | h204
  · exact exists_block_184_203 m h184 (Nat.lt_succ_iff.mp h204) ho
  exact exists_block_204_213 m h204 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 64 ≤ m → m ≤ 213 → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 213 < m → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem H1_holds : H1 := by
  intro m hm hM ho
  exact exists_of_range m hm hM ho

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1.H2 := by
  intro h1 h2 m hm ho
  rcases Nat.lt_or_ge 213 m with h | h
  · exact h2 m h ho
  · exact h1 m hm h ho

end OMA.R_oeis_a056927_R1_H2_R1
