import OMAReductions.R_oeis_a007491_R1
import Mathlib

/-
  Every n with 100 < n ≤ 250 has a prime strictly between n^2 and (n+1)^2.
  The leftover is the same claim for every n > 250.
-/

namespace OMA.R_oeis_a007491_R1_H2_R1

private theorem exists_101 :
    ∃ p : ℕ, 101 ^ 2 < p ∧ p < (101 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨10211, by decide, by decide, by norm_num⟩
private theorem exists_102 :
    ∃ p : ℕ, 102 ^ 2 < p ∧ p < (102 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨10427, by decide, by decide, by norm_num⟩
private theorem exists_103 :
    ∃ p : ℕ, 103 ^ 2 < p ∧ p < (103 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨10613, by decide, by decide, by norm_num⟩
private theorem exists_104 :
    ∃ p : ℕ, 104 ^ 2 < p ∧ p < (104 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨10831, by decide, by decide, by norm_num⟩
private theorem exists_105 :
    ∃ p : ℕ, 105 ^ 2 < p ∧ p < (105 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨11027, by decide, by decide, by norm_num⟩
private theorem exists_106 :
    ∃ p : ℕ, 106 ^ 2 < p ∧ p < (106 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨11239, by decide, by decide, by norm_num⟩
private theorem exists_107 :
    ∃ p : ℕ, 107 ^ 2 < p ∧ p < (107 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨11467, by decide, by decide, by norm_num⟩
private theorem exists_108 :
    ∃ p : ℕ, 108 ^ 2 < p ∧ p < (108 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨11677, by decide, by decide, by norm_num⟩
private theorem exists_109 :
    ∃ p : ℕ, 109 ^ 2 < p ∧ p < (109 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨11887, by decide, by decide, by norm_num⟩
private theorem exists_110 :
    ∃ p : ℕ, 110 ^ 2 < p ∧ p < (110 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨12101, by decide, by decide, by norm_num⟩
private theorem exists_111 :
    ∃ p : ℕ, 111 ^ 2 < p ∧ p < (111 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨12323, by decide, by decide, by norm_num⟩
private theorem exists_112 :
    ∃ p : ℕ, 112 ^ 2 < p ∧ p < (112 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨12547, by decide, by decide, by norm_num⟩
private theorem exists_113 :
    ∃ p : ℕ, 113 ^ 2 < p ∧ p < (113 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨12781, by decide, by decide, by norm_num⟩
private theorem exists_114 :
    ∃ p : ℕ, 114 ^ 2 < p ∧ p < (114 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨13001, by decide, by decide, by norm_num⟩
private theorem exists_115 :
    ∃ p : ℕ, 115 ^ 2 < p ∧ p < (115 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨13229, by decide, by decide, by norm_num⟩
private theorem exists_116 :
    ∃ p : ℕ, 116 ^ 2 < p ∧ p < (116 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨13457, by decide, by decide, by norm_num⟩
private theorem exists_117 :
    ∃ p : ℕ, 117 ^ 2 < p ∧ p < (117 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨13691, by decide, by decide, by norm_num⟩
private theorem exists_118 :
    ∃ p : ℕ, 118 ^ 2 < p ∧ p < (118 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨13931, by decide, by decide, by norm_num⟩
private theorem exists_119 :
    ∃ p : ℕ, 119 ^ 2 < p ∧ p < (119 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨14173, by decide, by decide, by norm_num⟩
private theorem exists_120 :
    ∃ p : ℕ, 120 ^ 2 < p ∧ p < (120 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨14401, by decide, by decide, by norm_num⟩
private theorem exists_121 :
    ∃ p : ℕ, 121 ^ 2 < p ∧ p < (121 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨14653, by decide, by decide, by norm_num⟩
private theorem exists_122 :
    ∃ p : ℕ, 122 ^ 2 < p ∧ p < (122 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨14887, by decide, by decide, by norm_num⟩
private theorem exists_123 :
    ∃ p : ℕ, 123 ^ 2 < p ∧ p < (123 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨15131, by decide, by decide, by norm_num⟩
private theorem exists_124 :
    ∃ p : ℕ, 124 ^ 2 < p ∧ p < (124 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨15377, by decide, by decide, by norm_num⟩
private theorem exists_125 :
    ∃ p : ℕ, 125 ^ 2 < p ∧ p < (125 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨15629, by decide, by decide, by norm_num⟩
private theorem exists_126 :
    ∃ p : ℕ, 126 ^ 2 < p ∧ p < (126 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨15877, by decide, by decide, by norm_num⟩
private theorem exists_127 :
    ∃ p : ℕ, 127 ^ 2 < p ∧ p < (127 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨16139, by decide, by decide, by norm_num⟩
private theorem exists_128 :
    ∃ p : ℕ, 128 ^ 2 < p ∧ p < (128 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨16411, by decide, by decide, by norm_num⟩
private theorem exists_129 :
    ∃ p : ℕ, 129 ^ 2 < p ∧ p < (129 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨16649, by decide, by decide, by norm_num⟩
private theorem exists_130 :
    ∃ p : ℕ, 130 ^ 2 < p ∧ p < (130 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨16901, by decide, by decide, by norm_num⟩
private theorem exists_131 :
    ∃ p : ℕ, 131 ^ 2 < p ∧ p < (131 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨17167, by decide, by decide, by norm_num⟩
private theorem exists_132 :
    ∃ p : ℕ, 132 ^ 2 < p ∧ p < (132 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨17431, by decide, by decide, by norm_num⟩
private theorem exists_133 :
    ∃ p : ℕ, 133 ^ 2 < p ∧ p < (133 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨17707, by decide, by decide, by norm_num⟩
private theorem exists_134 :
    ∃ p : ℕ, 134 ^ 2 < p ∧ p < (134 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨17957, by decide, by decide, by norm_num⟩
private theorem exists_135 :
    ∃ p : ℕ, 135 ^ 2 < p ∧ p < (135 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨18229, by decide, by decide, by norm_num⟩
private theorem exists_136 :
    ∃ p : ℕ, 136 ^ 2 < p ∧ p < (136 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨18503, by decide, by decide, by norm_num⟩
private theorem exists_137 :
    ∃ p : ℕ, 137 ^ 2 < p ∧ p < (137 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨18773, by decide, by decide, by norm_num⟩
private theorem exists_138 :
    ∃ p : ℕ, 138 ^ 2 < p ∧ p < (138 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨19051, by decide, by decide, by norm_num⟩
private theorem exists_139 :
    ∃ p : ℕ, 139 ^ 2 < p ∧ p < (139 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨19333, by decide, by decide, by norm_num⟩
private theorem exists_140 :
    ∃ p : ℕ, 140 ^ 2 < p ∧ p < (140 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨19603, by decide, by decide, by norm_num⟩
private theorem exists_141 :
    ∃ p : ℕ, 141 ^ 2 < p ∧ p < (141 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨19889, by decide, by decide, by norm_num⟩
private theorem exists_142 :
    ∃ p : ℕ, 142 ^ 2 < p ∧ p < (142 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨20173, by decide, by decide, by norm_num⟩
private theorem exists_143 :
    ∃ p : ℕ, 143 ^ 2 < p ∧ p < (143 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨20477, by decide, by decide, by norm_num⟩
private theorem exists_144 :
    ∃ p : ℕ, 144 ^ 2 < p ∧ p < (144 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨20743, by decide, by decide, by norm_num⟩
private theorem exists_145 :
    ∃ p : ℕ, 145 ^ 2 < p ∧ p < (145 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨21031, by decide, by decide, by norm_num⟩
private theorem exists_146 :
    ∃ p : ℕ, 146 ^ 2 < p ∧ p < (146 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨21317, by decide, by decide, by norm_num⟩
private theorem exists_147 :
    ∃ p : ℕ, 147 ^ 2 < p ∧ p < (147 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨21611, by decide, by decide, by norm_num⟩
private theorem exists_148 :
    ∃ p : ℕ, 148 ^ 2 < p ∧ p < (148 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨21911, by decide, by decide, by norm_num⟩
private theorem exists_149 :
    ∃ p : ℕ, 149 ^ 2 < p ∧ p < (149 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨22229, by decide, by decide, by norm_num⟩
private theorem exists_150 :
    ∃ p : ℕ, 150 ^ 2 < p ∧ p < (150 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨22501, by decide, by decide, by norm_num⟩
private theorem exists_151 :
    ∃ p : ℕ, 151 ^ 2 < p ∧ p < (151 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨22807, by decide, by decide, by norm_num⟩
private theorem exists_152 :
    ∃ p : ℕ, 152 ^ 2 < p ∧ p < (152 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨23117, by decide, by decide, by norm_num⟩
private theorem exists_153 :
    ∃ p : ℕ, 153 ^ 2 < p ∧ p < (153 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨23417, by decide, by decide, by norm_num⟩
private theorem exists_154 :
    ∃ p : ℕ, 154 ^ 2 < p ∧ p < (154 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨23719, by decide, by decide, by norm_num⟩
private theorem exists_155 :
    ∃ p : ℕ, 155 ^ 2 < p ∧ p < (155 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨24029, by decide, by decide, by norm_num⟩
private theorem exists_156 :
    ∃ p : ℕ, 156 ^ 2 < p ∧ p < (156 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨24337, by decide, by decide, by norm_num⟩
private theorem exists_157 :
    ∃ p : ℕ, 157 ^ 2 < p ∧ p < (157 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨24659, by decide, by decide, by norm_num⟩
private theorem exists_158 :
    ∃ p : ℕ, 158 ^ 2 < p ∧ p < (158 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨24967, by decide, by decide, by norm_num⟩
private theorem exists_159 :
    ∃ p : ℕ, 159 ^ 2 < p ∧ p < (159 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨25301, by decide, by decide, by norm_num⟩
private theorem exists_160 :
    ∃ p : ℕ, 160 ^ 2 < p ∧ p < (160 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨25601, by decide, by decide, by norm_num⟩
private theorem exists_161 :
    ∃ p : ℕ, 161 ^ 2 < p ∧ p < (161 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨25931, by decide, by decide, by norm_num⟩
private theorem exists_162 :
    ∃ p : ℕ, 162 ^ 2 < p ∧ p < (162 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨26249, by decide, by decide, by norm_num⟩
private theorem exists_163 :
    ∃ p : ℕ, 163 ^ 2 < p ∧ p < (163 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨26573, by decide, by decide, by norm_num⟩
private theorem exists_164 :
    ∃ p : ℕ, 164 ^ 2 < p ∧ p < (164 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨26903, by decide, by decide, by norm_num⟩
private theorem exists_165 :
    ∃ p : ℕ, 165 ^ 2 < p ∧ p < (165 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨27239, by decide, by decide, by norm_num⟩
private theorem exists_166 :
    ∃ p : ℕ, 166 ^ 2 < p ∧ p < (166 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨27581, by decide, by decide, by norm_num⟩
private theorem exists_167 :
    ∃ p : ℕ, 167 ^ 2 < p ∧ p < (167 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨27893, by decide, by decide, by norm_num⟩
private theorem exists_168 :
    ∃ p : ℕ, 168 ^ 2 < p ∧ p < (168 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨28229, by decide, by decide, by norm_num⟩
private theorem exists_169 :
    ∃ p : ℕ, 169 ^ 2 < p ∧ p < (169 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨28571, by decide, by decide, by norm_num⟩
private theorem exists_170 :
    ∃ p : ℕ, 170 ^ 2 < p ∧ p < (170 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨28901, by decide, by decide, by norm_num⟩
private theorem exists_171 :
    ∃ p : ℕ, 171 ^ 2 < p ∧ p < (171 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨29243, by decide, by decide, by norm_num⟩
private theorem exists_172 :
    ∃ p : ℕ, 172 ^ 2 < p ∧ p < (172 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨29587, by decide, by decide, by norm_num⟩
private theorem exists_173 :
    ∃ p : ℕ, 173 ^ 2 < p ∧ p < (173 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨29947, by decide, by decide, by norm_num⟩
private theorem exists_174 :
    ∃ p : ℕ, 174 ^ 2 < p ∧ p < (174 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨30293, by decide, by decide, by norm_num⟩
private theorem exists_175 :
    ∃ p : ℕ, 175 ^ 2 < p ∧ p < (175 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨30631, by decide, by decide, by norm_num⟩
private theorem exists_176 :
    ∃ p : ℕ, 176 ^ 2 < p ∧ p < (176 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨30977, by decide, by decide, by norm_num⟩
private theorem exists_177 :
    ∃ p : ℕ, 177 ^ 2 < p ∧ p < (177 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨31333, by decide, by decide, by norm_num⟩
private theorem exists_178 :
    ∃ p : ℕ, 178 ^ 2 < p ∧ p < (178 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨31687, by decide, by decide, by norm_num⟩
private theorem exists_179 :
    ∃ p : ℕ, 179 ^ 2 < p ∧ p < (179 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨32051, by decide, by decide, by norm_num⟩
private theorem exists_180 :
    ∃ p : ℕ, 180 ^ 2 < p ∧ p < (180 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨32401, by decide, by decide, by norm_num⟩
private theorem exists_181 :
    ∃ p : ℕ, 181 ^ 2 < p ∧ p < (181 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨32771, by decide, by decide, by norm_num⟩
private theorem exists_182 :
    ∃ p : ℕ, 182 ^ 2 < p ∧ p < (182 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨33149, by decide, by decide, by norm_num⟩
private theorem exists_183 :
    ∃ p : ℕ, 183 ^ 2 < p ∧ p < (183 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨33493, by decide, by decide, by norm_num⟩
private theorem exists_184 :
    ∃ p : ℕ, 184 ^ 2 < p ∧ p < (184 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨33857, by decide, by decide, by norm_num⟩
private theorem exists_185 :
    ∃ p : ℕ, 185 ^ 2 < p ∧ p < (185 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨34231, by decide, by decide, by norm_num⟩
private theorem exists_186 :
    ∃ p : ℕ, 186 ^ 2 < p ∧ p < (186 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨34603, by decide, by decide, by norm_num⟩
private theorem exists_187 :
    ∃ p : ℕ, 187 ^ 2 < p ∧ p < (187 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨34981, by decide, by decide, by norm_num⟩
private theorem exists_188 :
    ∃ p : ℕ, 188 ^ 2 < p ∧ p < (188 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨35353, by decide, by decide, by norm_num⟩
private theorem exists_189 :
    ∃ p : ℕ, 189 ^ 2 < p ∧ p < (189 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨35729, by decide, by decide, by norm_num⟩
private theorem exists_190 :
    ∃ p : ℕ, 190 ^ 2 < p ∧ p < (190 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨36107, by decide, by decide, by norm_num⟩
private theorem exists_191 :
    ∃ p : ℕ, 191 ^ 2 < p ∧ p < (191 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨36493, by decide, by decide, by norm_num⟩
private theorem exists_192 :
    ∃ p : ℕ, 192 ^ 2 < p ∧ p < (192 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨36871, by decide, by decide, by norm_num⟩
private theorem exists_193 :
    ∃ p : ℕ, 193 ^ 2 < p ∧ p < (193 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨37253, by decide, by decide, by norm_num⟩
private theorem exists_194 :
    ∃ p : ℕ, 194 ^ 2 < p ∧ p < (194 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨37643, by decide, by decide, by norm_num⟩
private theorem exists_195 :
    ∃ p : ℕ, 195 ^ 2 < p ∧ p < (195 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨38039, by decide, by decide, by norm_num⟩
private theorem exists_196 :
    ∃ p : ℕ, 196 ^ 2 < p ∧ p < (196 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨38431, by decide, by decide, by norm_num⟩
private theorem exists_197 :
    ∃ p : ℕ, 197 ^ 2 < p ∧ p < (197 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨38821, by decide, by decide, by norm_num⟩
private theorem exists_198 :
    ∃ p : ℕ, 198 ^ 2 < p ∧ p < (198 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨39209, by decide, by decide, by norm_num⟩
private theorem exists_199 :
    ∃ p : ℕ, 199 ^ 2 < p ∧ p < (199 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨39607, by decide, by decide, by norm_num⟩
private theorem exists_200 :
    ∃ p : ℕ, 200 ^ 2 < p ∧ p < (200 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨40009, by decide, by decide, by norm_num⟩
private theorem exists_201 :
    ∃ p : ℕ, 201 ^ 2 < p ∧ p < (201 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨40423, by decide, by decide, by norm_num⟩
private theorem exists_202 :
    ∃ p : ℕ, 202 ^ 2 < p ∧ p < (202 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨40813, by decide, by decide, by norm_num⟩
private theorem exists_203 :
    ∃ p : ℕ, 203 ^ 2 < p ∧ p < (203 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨41213, by decide, by decide, by norm_num⟩
private theorem exists_204 :
    ∃ p : ℕ, 204 ^ 2 < p ∧ p < (204 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨41617, by decide, by decide, by norm_num⟩
private theorem exists_205 :
    ∃ p : ℕ, 205 ^ 2 < p ∧ p < (205 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨42043, by decide, by decide, by norm_num⟩
private theorem exists_206 :
    ∃ p : ℕ, 206 ^ 2 < p ∧ p < (206 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨42437, by decide, by decide, by norm_num⟩
private theorem exists_207 :
    ∃ p : ℕ, 207 ^ 2 < p ∧ p < (207 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨42853, by decide, by decide, by norm_num⟩
private theorem exists_208 :
    ∃ p : ℕ, 208 ^ 2 < p ∧ p < (208 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨43271, by decide, by decide, by norm_num⟩
private theorem exists_209 :
    ∃ p : ℕ, 209 ^ 2 < p ∧ p < (209 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨43691, by decide, by decide, by norm_num⟩
private theorem exists_210 :
    ∃ p : ℕ, 210 ^ 2 < p ∧ p < (210 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨44101, by decide, by decide, by norm_num⟩
private theorem exists_211 :
    ∃ p : ℕ, 211 ^ 2 < p ∧ p < (211 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨44531, by decide, by decide, by norm_num⟩
private theorem exists_212 :
    ∃ p : ℕ, 212 ^ 2 < p ∧ p < (212 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨44953, by decide, by decide, by norm_num⟩
private theorem exists_213 :
    ∃ p : ℕ, 213 ^ 2 < p ∧ p < (213 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨45377, by decide, by decide, by norm_num⟩
private theorem exists_214 :
    ∃ p : ℕ, 214 ^ 2 < p ∧ p < (214 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨45817, by decide, by decide, by norm_num⟩
private theorem exists_215 :
    ∃ p : ℕ, 215 ^ 2 < p ∧ p < (215 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨46229, by decide, by decide, by norm_num⟩
private theorem exists_216 :
    ∃ p : ℕ, 216 ^ 2 < p ∧ p < (216 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨46663, by decide, by decide, by norm_num⟩
private theorem exists_217 :
    ∃ p : ℕ, 217 ^ 2 < p ∧ p < (217 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨47093, by decide, by decide, by norm_num⟩
private theorem exists_218 :
    ∃ p : ℕ, 218 ^ 2 < p ∧ p < (218 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨47527, by decide, by decide, by norm_num⟩
private theorem exists_219 :
    ∃ p : ℕ, 219 ^ 2 < p ∧ p < (219 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨47963, by decide, by decide, by norm_num⟩
private theorem exists_220 :
    ∃ p : ℕ, 220 ^ 2 < p ∧ p < (220 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨48407, by decide, by decide, by norm_num⟩
private theorem exists_221 :
    ∃ p : ℕ, 221 ^ 2 < p ∧ p < (221 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨48847, by decide, by decide, by norm_num⟩
private theorem exists_222 :
    ∃ p : ℕ, 222 ^ 2 < p ∧ p < (222 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨49297, by decide, by decide, by norm_num⟩
private theorem exists_223 :
    ∃ p : ℕ, 223 ^ 2 < p ∧ p < (223 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨49739, by decide, by decide, by norm_num⟩
private theorem exists_224 :
    ∃ p : ℕ, 224 ^ 2 < p ∧ p < (224 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨50177, by decide, by decide, by norm_num⟩
private theorem exists_225 :
    ∃ p : ℕ, 225 ^ 2 < p ∧ p < (225 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨50627, by decide, by decide, by norm_num⟩
private theorem exists_226 :
    ∃ p : ℕ, 226 ^ 2 < p ∧ p < (226 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨51109, by decide, by decide, by norm_num⟩
private theorem exists_227 :
    ∃ p : ℕ, 227 ^ 2 < p ∧ p < (227 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨51539, by decide, by decide, by norm_num⟩
private theorem exists_228 :
    ∃ p : ℕ, 228 ^ 2 < p ∧ p < (228 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨51991, by decide, by decide, by norm_num⟩
private theorem exists_229 :
    ∃ p : ℕ, 229 ^ 2 < p ∧ p < (229 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨52453, by decide, by decide, by norm_num⟩
private theorem exists_230 :
    ∃ p : ℕ, 230 ^ 2 < p ∧ p < (230 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨52901, by decide, by decide, by norm_num⟩
private theorem exists_231 :
    ∃ p : ℕ, 231 ^ 2 < p ∧ p < (231 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨53377, by decide, by decide, by norm_num⟩
private theorem exists_232 :
    ∃ p : ℕ, 232 ^ 2 < p ∧ p < (232 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨53831, by decide, by decide, by norm_num⟩
private theorem exists_233 :
    ∃ p : ℕ, 233 ^ 2 < p ∧ p < (233 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨54293, by decide, by decide, by norm_num⟩
private theorem exists_234 :
    ∃ p : ℕ, 234 ^ 2 < p ∧ p < (234 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨54767, by decide, by decide, by norm_num⟩
private theorem exists_235 :
    ∃ p : ℕ, 235 ^ 2 < p ∧ p < (235 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨55229, by decide, by decide, by norm_num⟩
private theorem exists_236 :
    ∃ p : ℕ, 236 ^ 2 < p ∧ p < (236 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨55697, by decide, by decide, by norm_num⟩
private theorem exists_237 :
    ∃ p : ℕ, 237 ^ 2 < p ∧ p < (237 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨56171, by decide, by decide, by norm_num⟩
private theorem exists_238 :
    ∃ p : ℕ, 238 ^ 2 < p ∧ p < (238 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨56659, by decide, by decide, by norm_num⟩
private theorem exists_239 :
    ∃ p : ℕ, 239 ^ 2 < p ∧ p < (239 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨57131, by decide, by decide, by norm_num⟩
private theorem exists_240 :
    ∃ p : ℕ, 240 ^ 2 < p ∧ p < (240 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨57601, by decide, by decide, by norm_num⟩
private theorem exists_241 :
    ∃ p : ℕ, 241 ^ 2 < p ∧ p < (241 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨58099, by decide, by decide, by norm_num⟩
private theorem exists_242 :
    ∃ p : ℕ, 242 ^ 2 < p ∧ p < (242 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨58567, by decide, by decide, by norm_num⟩
private theorem exists_243 :
    ∃ p : ℕ, 243 ^ 2 < p ∧ p < (243 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨59051, by decide, by decide, by norm_num⟩
private theorem exists_244 :
    ∃ p : ℕ, 244 ^ 2 < p ∧ p < (244 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨59539, by decide, by decide, by norm_num⟩
private theorem exists_245 :
    ∃ p : ℕ, 245 ^ 2 < p ∧ p < (245 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨60029, by decide, by decide, by norm_num⟩
private theorem exists_246 :
    ∃ p : ℕ, 246 ^ 2 < p ∧ p < (246 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨60521, by decide, by decide, by norm_num⟩
private theorem exists_247 :
    ∃ p : ℕ, 247 ^ 2 < p ∧ p < (247 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨61027, by decide, by decide, by norm_num⟩
private theorem exists_248 :
    ∃ p : ℕ, 248 ^ 2 < p ∧ p < (248 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨61507, by decide, by decide, by norm_num⟩
private theorem exists_249 :
    ∃ p : ℕ, 249 ^ 2 < p ∧ p < (249 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨62003, by decide, by decide, by norm_num⟩
private theorem exists_250 :
    ∃ p : ℕ, 250 ^ 2 < p ∧ p < (250 + 1) ^ 2 ∧ p.Prime := by
  refine ⟨62501, by decide, by decide, by norm_num⟩

private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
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
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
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
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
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
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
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
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  interval_cases n
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_250 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 250) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 250) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hlo : 101 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 250 := hN
  rcases Nat.lt_or_ge n 121 with hcut121 | hcut121
  · exact exists_block_101_120 n hlo (Nat.lt_succ_iff.mp hcut121) h1
  rcases Nat.lt_or_ge n 141 with hcut141 | hcut141
  · exact exists_block_121_140 n hcut121 (Nat.lt_succ_iff.mp hcut141) h1
  rcases Nat.lt_or_ge n 161 with hcut161 | hcut161
  · exact exists_block_141_160 n hcut141 (Nat.lt_succ_iff.mp hcut161) h1
  rcases Nat.lt_or_ge n 181 with hcut181 | hcut181
  · exact exists_block_161_180 n hcut161 (Nat.lt_succ_iff.mp hcut181) h1
  rcases Nat.lt_or_ge n 201 with hcut201 | hcut201
  · exact exists_block_181_200 n hcut181 (Nat.lt_succ_iff.mp hcut201) h1
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hcut201 (Nat.lt_succ_iff.mp hcut221) h1
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h1
  exact exists_block_241_250 n hcut241 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → 1 ≤ n →
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 1 ≤ n →
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a007491_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a007491_R1_H2_R1
