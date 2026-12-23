import OMAReductions.R_oeis_a062251_R1
import Mathlib

/-
  Every n with 100 < n ≤ 250 is (p + 1)/(q + 1) for primes p and q.
  The leftover is the same claim for every n > 250.
-/

namespace OMA.R_oeis_a062251_R1_H2_R1

private theorem exists_101 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 101 * (q + 1) := by
  refine ⟨2423, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_102 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 102 * (q + 1) := by
  refine ⟨1223, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_103 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 103 * (q + 1) := by
  refine ⟨617, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_104 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 104 * (q + 1) := by
  refine ⟨311, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_105 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 105 * (q + 1) := by
  refine ⟨419, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_106 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 106 * (q + 1) := by
  refine ⟨317, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_107 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 107 * (q + 1) := by
  refine ⟨641, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_108 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 108 * (q + 1) := by
  refine ⟨431, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_109 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 109 * (q + 1) := by
  refine ⟨653, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_110 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 110 * (q + 1) := by
  refine ⟨439, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_111 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 111 * (q + 1) := by
  refine ⟨443, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_112 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 112 * (q + 1) := by
  refine ⟨1567, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_113 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 113 * (q + 1) := by
  refine ⟨677, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_114 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 114 * (q + 1) := by
  refine ⟨683, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_115 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 115 * (q + 1) := by
  refine ⟨919, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_116 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 116 * (q + 1) := by
  refine ⟨347, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_117 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 117 * (q + 1) := by
  refine ⟨467, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_118 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 118 * (q + 1) := by
  refine ⟨353, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_119 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 119 * (q + 1) := by
  refine ⟨1427, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_120 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 120 * (q + 1) := by
  refine ⟨359, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_121 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 121 * (q + 1) := by
  refine ⟨967, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_122 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 122 * (q + 1) := by
  refine ⟨487, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_123 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 123 * (q + 1) := by
  refine ⟨491, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_124 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 124 * (q + 1) := by
  refine ⟨743, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_125 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 125 * (q + 1) := by
  refine ⟨499, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_126 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 126 * (q + 1) := by
  refine ⟨503, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_127 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 127 * (q + 1) := by
  refine ⟨761, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_128 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 128 * (q + 1) := by
  refine ⟨383, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_129 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 129 * (q + 1) := by
  refine ⟨773, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_130 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 130 * (q + 1) := by
  refine ⟨389, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_131 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 131 * (q + 1) := by
  refine ⟨523, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_132 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 132 * (q + 1) := by
  refine ⟨1583, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_133 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 133 * (q + 1) := by
  refine ⟨797, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_134 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 134 * (q + 1) := by
  refine ⟨401, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_135 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 135 * (q + 1) := by
  refine ⟨809, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_136 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 136 * (q + 1) := by
  refine ⟨1087, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_137 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 137 * (q + 1) := by
  refine ⟨547, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_138 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 138 * (q + 1) := by
  refine ⟨827, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_139 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 139 * (q + 1) := by
  refine ⟨1667, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_140 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 140 * (q + 1) := by
  refine ⟨419, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_141 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 141 * (q + 1) := by
  refine ⟨563, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_142 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 142 * (q + 1) := by
  refine ⟨1987, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_143 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 143 * (q + 1) := by
  refine ⟨571, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_144 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 144 * (q + 1) := by
  refine ⟨431, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_145 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 145 * (q + 1) := by
  refine ⟨2029, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_146 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 146 * (q + 1) := by
  refine ⟨6131, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_147 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 147 * (q + 1) := by
  refine ⟨587, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_148 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 148 * (q + 1) := by
  refine ⟨443, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_149 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 149 * (q + 1) := by
  refine ⟨1787, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_150 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 150 * (q + 1) := by
  refine ⟨449, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_151 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 151 * (q + 1) := by
  refine ⟨1811, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_152 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 152 * (q + 1) := by
  refine ⟨607, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_153 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 153 * (q + 1) := by
  refine ⟨1223, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_154 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 154 * (q + 1) := by
  refine ⟨461, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_155 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 155 * (q + 1) := by
  refine ⟨619, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_156 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 156 * (q + 1) := by
  refine ⟨467, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_157 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 157 * (q + 1) := by
  refine ⟨941, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_158 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 158 * (q + 1) := by
  refine ⟨631, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_159 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 159 * (q + 1) := by
  refine ⟨953, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_160 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 160 * (q + 1) := by
  refine ⟨479, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_161 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 161 * (q + 1) := by
  refine ⟨643, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_162 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 162 * (q + 1) := by
  refine ⟨647, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_163 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 163 * (q + 1) := by
  refine ⟨977, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_164 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 164 * (q + 1) := by
  refine ⟨491, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_165 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 165 * (q + 1) := by
  refine ⟨659, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_166 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 166 * (q + 1) := by
  refine ⟨1327, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_167 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 167 * (q + 1) := by
  refine ⟨2003, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_168 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 168 * (q + 1) := by
  refine ⟨503, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_169 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 169 * (q + 1) := by
  refine ⟨1013, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_170 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 170 * (q + 1) := by
  refine ⟨509, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_171 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 171 * (q + 1) := by
  refine ⟨683, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_172 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 172 * (q + 1) := by
  refine ⟨1031, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_173 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 173 * (q + 1) := by
  refine ⟨691, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_174 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 174 * (q + 1) := by
  refine ⟨521, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_175 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 175 * (q + 1) := by
  refine ⟨1049, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_176 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 176 * (q + 1) := by
  refine ⟨2111, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_177 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 177 * (q + 1) := by
  refine ⟨1061, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_178 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 178 * (q + 1) := by
  refine ⟨1423, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_179 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 179 * (q + 1) := by
  refine ⟨3221, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_180 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 180 * (q + 1) := by
  refine ⟨719, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_181 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 181 * (q + 1) := by
  refine ⟨1447, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_182 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 182 * (q + 1) := by
  refine ⟨727, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_183 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 183 * (q + 1) := by
  refine ⟨1097, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_184 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 184 * (q + 1) := by
  refine ⟨1103, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_185 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 185 * (q + 1) := by
  refine ⟨739, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_186 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 186 * (q + 1) := by
  refine ⟨557, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_187 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 187 * (q + 1) := by
  refine ⟨2243, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_188 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 188 * (q + 1) := by
  refine ⟨563, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_189 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 189 * (q + 1) := by
  refine ⟨1511, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_190 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 190 * (q + 1) := by
  refine ⟨569, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_191 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 191 * (q + 1) := by
  refine ⟨4583, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_192 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 192 * (q + 1) := by
  refine ⟨1151, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_193 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 193 * (q + 1) := by
  refine ⟨1543, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_194 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 194 * (q + 1) := by
  refine ⟨1163, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_195 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 195 * (q + 1) := by
  refine ⟨1559, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_196 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 196 * (q + 1) := by
  refine ⟨587, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_197 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 197 * (q + 1) := by
  refine ⟨787, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_198 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 198 * (q + 1) := by
  refine ⟨593, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_199 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 199 * (q + 1) := by
  refine ⟨1193, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_200 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 200 * (q + 1) := by
  refine ⟨599, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_201 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 201 * (q + 1) := by
  refine ⟨1607, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_202 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 202 * (q + 1) := by
  refine ⟨2423, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_203 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 203 * (q + 1) := by
  refine ⟨811, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_204 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 204 * (q + 1) := by
  refine ⟨1223, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_205 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 205 * (q + 1) := by
  refine ⟨1229, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_206 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 206 * (q + 1) := by
  refine ⟨617, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_207 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 207 * (q + 1) := by
  refine ⟨827, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_208 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 208 * (q + 1) := by
  refine ⟨1663, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_209 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 209 * (q + 1) := by
  refine ⟨3761, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_210 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 210 * (q + 1) := by
  refine ⟨839, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_211 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 211 * (q + 1) := by
  refine ⟨2531, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_212 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 212 * (q + 1) := by
  refine ⟨2543, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_213 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 213 * (q + 1) := by
  refine ⟨1277, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_214 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 214 * (q + 1) := by
  refine ⟨641, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_215 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 215 * (q + 1) := by
  refine ⟨859, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_216 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 216 * (q + 1) := by
  refine ⟨647, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_217 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 217 * (q + 1) := by
  refine ⟨1301, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_218 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 218 * (q + 1) := by
  refine ⟨653, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_219 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 219 * (q + 1) := by
  refine ⟨6569, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_220 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 220 * (q + 1) := by
  refine ⟨659, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_221 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 221 * (q + 1) := by
  refine ⟨883, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_222 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 222 * (q + 1) := by
  refine ⟨887, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_223 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 223 * (q + 1) := by
  refine ⟨1783, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_224 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 224 * (q + 1) := by
  refine ⟨2687, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_225 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 225 * (q + 1) := by
  refine ⟨2699, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_226 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 226 * (q + 1) := by
  refine ⟨677, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_227 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 227 * (q + 1) := by
  refine ⟨907, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_228 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 228 * (q + 1) := by
  refine ⟨683, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_229 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 229 * (q + 1) := by
  refine ⟨1373, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_230 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 230 * (q + 1) := by
  refine ⟨919, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_231 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 231 * (q + 1) := by
  refine ⟨1847, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_232 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 232 * (q + 1) := by
  refine ⟨4639, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_233 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 233 * (q + 1) := by
  refine ⟨5591, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_234 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 234 * (q + 1) := by
  refine ⟨701, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_235 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 235 * (q + 1) := by
  refine ⟨1409, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_236 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 236 * (q + 1) := by
  refine ⟨7079, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_237 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 237 * (q + 1) := by
  refine ⟨947, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_238 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 238 * (q + 1) := by
  refine ⟨1427, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_239 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 239 * (q + 1) := by
  refine ⟨1433, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_240 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 240 * (q + 1) := by
  refine ⟨719, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_241 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 241 * (q + 1) := by
  refine ⟨3373, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_242 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 242 * (q + 1) := by
  refine ⟨967, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_243 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 243 * (q + 1) := by
  refine ⟨971, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_244 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 244 * (q + 1) := by
  refine ⟨1951, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_245 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 245 * (q + 1) := by
  refine ⟨2939, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_246 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 246 * (q + 1) := by
  refine ⟨983, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_247 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 247 * (q + 1) := by
  refine ⟨1481, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_248 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 248 * (q + 1) := by
  refine ⟨743, 2, by norm_num, by norm_num, by decide⟩
private theorem exists_249 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 249 * (q + 1) := by
  refine ⟨1493, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_250 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 250 * (q + 1) := by
  refine ⟨1499, 5, by norm_num, by norm_num, by decide⟩

private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (h1 : 1 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → 1 ≤ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a062251_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a062251_R1_H2_R1
