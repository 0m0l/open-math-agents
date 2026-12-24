import OMAReductions.R_oeis_a196935_R1
import Mathlib

/-
  Every p with 101 ≤ p ≤ 250: if p is prime, 2p = a + b with primes a < b.
  The leftover is every p > 250.
-/

namespace OMA.R_oeis_a196935_R1_H1_R1

private theorem exists_101 (hp : Nat.Prime 101) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 101 :=
  ⟨3, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 102 :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 103 :=
  ⟨7, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 104 :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 105 :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 106 :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 107 :=
  ⟨3, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 108 :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 109 :=
  ⟨7, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 110 :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 111 :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 112 :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 113 :=
  ⟨3, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 114 :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 115 :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 116 :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 117 :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 118 :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 119 :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 120 :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 121 :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 122 :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 123 :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 124 :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 125 :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 126 :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 127 :=
  ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 128 :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 129 :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 130 :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 131 :=
  ⟨5, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 132 :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 133 :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 134 :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 135 :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 136 :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 137 :=
  ⟨3, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 138 :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 139 :=
  ⟨7, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 140 :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 141 :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 142 :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 143 :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 144 :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 145 :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 146 :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 147 :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 148 :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 149 :=
  ⟨5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 150 :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 151 :=
  ⟨19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 152 :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 153 :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 154 :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 155 :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 156 :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 157 :=
  ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 158 :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 159 :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 160 :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 161 :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 162 :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 163 :=
  ⟨13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 164 :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 165 :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 166 :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 167 :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 168 :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 169 :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 170 :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 171 :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 172 :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 173 :=
  ⟨29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 174 :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 175 :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 176 :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 177 :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 178 :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 179 :=
  ⟨5, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 180 :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 181 :=
  ⟨3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 182 :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 183 :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 184 :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 185 :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 186 :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 187 :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 188 :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 189 :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 190 :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 191 :=
  ⟨3, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 192 :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 193 :=
  ⟨3, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 194 :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 195 :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 196 :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 197 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 198 :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 199 :=
  ⟨19, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 200 :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 201 :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 202 :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 203 :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 204 :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 205 :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 206 :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 207 :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 208 :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 209 :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 210 :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 211 :=
  ⟨3, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 212 :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 213 :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 214 :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 215 :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 216 :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 217 :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 218 :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 219 :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 220 :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 221 :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 222 :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 223 :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 224 :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 225 :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 226 :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 227 :=
  ⟨5, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 228 :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 229 :=
  ⟨19, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 230 :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 231 :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 232 :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 233 :=
  ⟨3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 234 :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 235 :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 236 :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 237 :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 238 :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 239 :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 240 :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 241 :=
  ⟨3, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 242 :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 243 :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 244 :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 245 :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 246 :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 247 :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 248 :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 249 :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 250 :=
  absurd hp (by norm_num)
private theorem exists_block_101_120 (p : ℕ) (hlo : 101 ≤ p) (hhi : p ≤ 120) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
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
private theorem exists_block_121_140 (p : ℕ) (hlo : 121 ≤ p) (hhi : p ≤ 140) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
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
private theorem exists_block_141_160 (p : ℕ) (hlo : 141 ≤ p) (hhi : p ≤ 160) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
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
private theorem exists_block_161_180 (p : ℕ) (hlo : 161 ≤ p) (hhi : p ≤ 180) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_161 hp
  · exact exists_162 hp
  · exact exists_163 hp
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
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
private theorem exists_block_181_200 (p : ℕ) (hlo : 181 ≤ p) (hhi : p ≤ 200) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_181 hp
  · exact exists_182 hp
  · exact exists_183 hp
  · exact exists_184 hp
  · exact exists_185 hp
  · exact exists_186 hp
  · exact exists_187 hp
  · exact exists_188 hp
  · exact exists_189 hp
  · exact exists_190 hp
  · exact exists_191 hp
  · exact exists_192 hp
  · exact exists_193 hp
  · exact exists_194 hp
  · exact exists_195 hp
  · exact exists_196 hp
  · exact exists_197 hp
  · exact exists_198 hp
  · exact exists_199 hp
  · exact exists_200 hp
private theorem exists_block_201_220 (p : ℕ) (hlo : 201 ≤ p) (hhi : p ≤ 220) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_201 hp
  · exact exists_202 hp
  · exact exists_203 hp
  · exact exists_204 hp
  · exact exists_205 hp
  · exact exists_206 hp
  · exact exists_207 hp
  · exact exists_208 hp
  · exact exists_209 hp
  · exact exists_210 hp
  · exact exists_211 hp
  · exact exists_212 hp
  · exact exists_213 hp
  · exact exists_214 hp
  · exact exists_215 hp
  · exact exists_216 hp
  · exact exists_217 hp
  · exact exists_218 hp
  · exact exists_219 hp
  · exact exists_220 hp
private theorem exists_block_221_240 (p : ℕ) (hlo : 221 ≤ p) (hhi : p ≤ 240) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_221 hp
  · exact exists_222 hp
  · exact exists_223 hp
  · exact exists_224 hp
  · exact exists_225 hp
  · exact exists_226 hp
  · exact exists_227 hp
  · exact exists_228 hp
  · exact exists_229 hp
  · exact exists_230 hp
  · exact exists_231 hp
  · exact exists_232 hp
  · exact exists_233 hp
  · exact exists_234 hp
  · exact exists_235 hp
  · exact exists_236 hp
  · exact exists_237 hp
  · exact exists_238 hp
  · exact exists_239 hp
  · exact exists_240 hp
private theorem exists_block_241_250 (p : ℕ) (hlo : 241 ≤ p) (hhi : p ≤ 250) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_241 hp
  · exact exists_242 hp
  · exact exists_243 hp
  · exact exists_244 hp
  · exact exists_245 hp
  · exact exists_246 hp
  · exact exists_247 hp
  · exact exists_248 hp
  · exact exists_249 hp
  · exact exists_250 hp

private theorem exists_of_range (p : ℕ) (hn : 100 < p) (hN : p ≤ 250) (hp : p.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  rcases Nat.lt_or_ge p 121 with h121 | h121
  · exact exists_block_101_120 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) hp
  rcases Nat.lt_or_ge p 141 with h141 | h141
  · exact exists_block_121_140 p h121 (Nat.lt_succ_iff.mp h141) hp
  rcases Nat.lt_or_ge p 161 with h161 | h161
  · exact exists_block_141_160 p h141 (Nat.lt_succ_iff.mp h161) hp
  rcases Nat.lt_or_ge p 181 with h181 | h181
  · exact exists_block_161_180 p h161 (Nat.lt_succ_iff.mp h181) hp
  rcases Nat.lt_or_ge p 201 with h201 | h201
  · exact exists_block_181_200 p h181 (Nat.lt_succ_iff.mp h201) hp
  rcases Nat.lt_or_ge p 221 with h221 | h221
  · exact exists_block_201_220 p h201 (Nat.lt_succ_iff.mp h221) hp
  rcases Nat.lt_or_ge p 241 with h241 | h241
  · exact exists_block_221_240 p h221 (Nat.lt_succ_iff.mp h241) hp
  exact exists_block_241_250 p h241 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 100 < p → p ≤ 250 → p.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

def H2 : Prop :=
  ∀ p : ℕ, 250 < p → p.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a196935_R1.H1 := by
  intro h1 h2 p hp hl
  rcases Nat.lt_or_ge 250 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a196935_R1_H1_R1
