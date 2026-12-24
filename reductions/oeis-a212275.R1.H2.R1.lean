import OMAReductions.R_oeis_a212275_R1
import Mathlib

/-
  Every c with 101 ≤ c ≤ 250: if c % 2 = 1, some t > 0 has 4c^2t^2 + 1 prime.
  The leftover is every c > 250.
-/

namespace OMA.R_oeis_a212275_R1_H2_R1

private theorem exists_101 (hm : 101 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 101 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_102 (hm : 102 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 102 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_103 (hm : 103 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 103 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_104 (hm : 104 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 104 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_105 (hm : 105 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 105 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_106 (hm : 106 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 106 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_107 (hm : 107 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 107 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_108 (hm : 108 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 108 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_109 (hm : 109 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 109 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_110 (hm : 110 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 110 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_111 (hm : 111 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 111 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_112 (hm : 112 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 112 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_113 (hm : 113 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 113 ^ 2 * t ^ 2 + 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_114 (hm : 114 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 114 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_115 (hm : 115 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 115 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_116 (hm : 116 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 116 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_117 (hm : 117 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 117 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_118 (hm : 118 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 118 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_119 (hm : 119 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 119 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_120 (hm : 120 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 120 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_121 (hm : 121 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 121 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_122 (hm : 122 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 122 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_123 (hm : 123 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 123 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_124 (hm : 124 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 124 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_125 (hm : 125 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 125 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_126 (hm : 126 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 126 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_127 (hm : 127 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 127 ^ 2 * t ^ 2 + 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_128 (hm : 128 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 128 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_129 (hm : 129 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 129 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_130 (hm : 130 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 130 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_131 (hm : 131 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 131 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_132 (hm : 132 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 132 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_133 (hm : 133 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 133 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_134 (hm : 134 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 134 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_135 (hm : 135 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 135 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_136 (hm : 136 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 136 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_137 (hm : 137 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 137 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_138 (hm : 138 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 138 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_139 (hm : 139 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 139 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_140 (hm : 140 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 140 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_141 (hm : 141 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 141 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_142 (hm : 142 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 142 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_143 (hm : 143 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 143 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_144 (hm : 144 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 144 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_145 (hm : 145 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 145 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_146 (hm : 146 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 146 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_147 (hm : 147 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 147 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_148 (hm : 148 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 148 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_149 (hm : 149 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 149 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_150 (hm : 150 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 150 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_151 (hm : 151 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 151 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_152 (hm : 152 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 152 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_153 (hm : 153 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 153 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_154 (hm : 154 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 154 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_155 (hm : 155 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 155 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_156 (hm : 156 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 156 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_157 (hm : 157 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 157 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_158 (hm : 158 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 158 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_159 (hm : 159 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 159 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_160 (hm : 160 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 160 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_161 (hm : 161 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 161 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_162 (hm : 162 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 162 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_163 (hm : 163 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 163 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_164 (hm : 164 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 164 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_165 (hm : 165 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 165 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_166 (hm : 166 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 166 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_167 (hm : 167 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 167 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_168 (hm : 168 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 168 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_169 (hm : 169 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 169 ^ 2 * t ^ 2 + 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_170 (hm : 170 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 170 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_171 (hm : 171 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 171 ^ 2 * t ^ 2 + 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_172 (hm : 172 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 172 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_173 (hm : 173 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 173 ^ 2 * t ^ 2 + 1) :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_174 (hm : 174 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 174 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_175 (hm : 175 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 175 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_176 (hm : 176 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 176 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_177 (hm : 177 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 177 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_178 (hm : 178 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 178 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_179 (hm : 179 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 179 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_180 (hm : 180 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 180 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_181 (hm : 181 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 181 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_182 (hm : 182 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 182 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_183 (hm : 183 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 183 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_184 (hm : 184 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 184 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_185 (hm : 185 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 185 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_186 (hm : 186 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 186 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_187 (hm : 187 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 187 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_188 (hm : 188 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 188 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_189 (hm : 189 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 189 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_190 (hm : 190 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 190 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_191 (hm : 191 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 191 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_192 (hm : 192 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 192 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_193 (hm : 193 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 193 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_194 (hm : 194 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 194 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_195 (hm : 195 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 195 ^ 2 * t ^ 2 + 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_196 (hm : 196 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 196 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_197 (hm : 197 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 197 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_198 (hm : 198 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 198 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_199 (hm : 199 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 199 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200 (hm : 200 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 200 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_201 (hm : 201 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 201 ^ 2 * t ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_202 (hm : 202 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 202 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_203 (hm : 203 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 203 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_204 (hm : 204 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 204 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_205 (hm : 205 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 205 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_206 (hm : 206 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 206 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_207 (hm : 207 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 207 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_208 (hm : 208 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 208 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_209 (hm : 209 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 209 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_210 (hm : 210 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 210 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_211 (hm : 211 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 211 ^ 2 * t ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_212 (hm : 212 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 212 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_213 (hm : 213 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 213 ^ 2 * t ^ 2 + 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_214 (hm : 214 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 214 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_215 (hm : 215 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 215 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_216 (hm : 216 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 216 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_217 (hm : 217 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 217 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_218 (hm : 218 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 218 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_219 (hm : 219 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 219 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_220 (hm : 220 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 220 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_221 (hm : 221 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 221 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_222 (hm : 222 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 222 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_223 (hm : 223 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 223 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_224 (hm : 224 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 224 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_225 (hm : 225 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 225 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_226 (hm : 226 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 226 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_227 (hm : 227 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 227 ^ 2 * t ^ 2 + 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_228 (hm : 228 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 228 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_229 (hm : 229 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 229 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_230 (hm : 230 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 230 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_231 (hm : 231 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 231 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_232 (hm : 232 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 232 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_233 (hm : 233 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 233 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_234 (hm : 234 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 234 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_235 (hm : 235 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 235 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_236 (hm : 236 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 236 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_237 (hm : 237 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 237 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_238 (hm : 238 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 238 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_239 (hm : 239 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 239 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_240 (hm : 240 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 240 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_241 (hm : 241 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 241 ^ 2 * t ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_242 (hm : 242 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 242 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_243 (hm : 243 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 243 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_244 (hm : 244 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 244 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_245 (hm : 245 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 245 ^ 2 * t ^ 2 + 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_246 (hm : 246 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 246 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_247 (hm : 247 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 247 ^ 2 * t ^ 2 + 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_248 (hm : 248 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 248 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_249 (hm : 249 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 249 ^ 2 * t ^ 2 + 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_250 (hm : 250 % 2 = 1) : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * 250 ^ 2 * t ^ 2 + 1) :=
  absurd hm (by decide)
private theorem exists_block_101_120 (c : ℕ) (hlo : 101 ≤ c) (hhi : c ≤ 120) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
private theorem exists_block_121_140 (c : ℕ) (hlo : 121 ≤ c) (hhi : c ≤ 140) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
private theorem exists_block_141_160 (c : ℕ) (hlo : 141 ≤ c) (hhi : c ≤ 160) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
  · exact exists_160 hm
private theorem exists_block_161_180 (c : ℕ) (hlo : 161 ≤ c) (hhi : c ≤ 180) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_161 hm
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
  · exact exists_180 hm
private theorem exists_block_181_200 (c : ℕ) (hlo : 181 ≤ c) (hhi : c ≤ 200) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_181 hm
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
  · exact exists_200 hm
private theorem exists_block_201_220 (c : ℕ) (hlo : 201 ≤ c) (hhi : c ≤ 220) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_201 hm
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
  · exact exists_220 hm
private theorem exists_block_221_240 (c : ℕ) (hlo : 221 ≤ c) (hhi : c ≤ 240) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_221 hm
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
  · exact exists_240 hm
private theorem exists_block_241_250 (c : ℕ) (hlo : 241 ≤ c) (hhi : c ≤ 250) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  interval_cases c
  · exact exists_241 hm
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm

private theorem exists_of_range (c : ℕ) (hn : 100 < c) (hN : c ≤ 250) (hm : c % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1) := by
  rcases Nat.lt_or_ge c 121 with h121 | h121
  · exact exists_block_101_120 c (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h121) hm
  rcases Nat.lt_or_ge c 141 with h141 | h141
  · exact exists_block_121_140 c h121 (Nat.lt_succ_iff.mp h141) hm
  rcases Nat.lt_or_ge c 161 with h161 | h161
  · exact exists_block_141_160 c h141 (Nat.lt_succ_iff.mp h161) hm
  rcases Nat.lt_or_ge c 181 with h181 | h181
  · exact exists_block_161_180 c h161 (Nat.lt_succ_iff.mp h181) hm
  rcases Nat.lt_or_ge c 201 with h201 | h201
  · exact exists_block_181_200 c h181 (Nat.lt_succ_iff.mp h201) hm
  rcases Nat.lt_or_ge c 221 with h221 | h221
  · exact exists_block_201_220 c h201 (Nat.lt_succ_iff.mp h221) hm
  rcases Nat.lt_or_ge c 241 with h241 | h241
  · exact exists_block_221_240 c h221 (Nat.lt_succ_iff.mp h241) hm
  exact exists_block_241_250 c h241 hN hm

def H1 : Prop :=
  ∀ c : ℕ, 100 < c → c ≤ 250 → c % 2 = 1 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop :=
  ∀ c : ℕ, 250 < c → c % 2 = 1 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

theorem H1_holds : H1 := by
  intro c hn hN hm
  exact exists_of_range c hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a212275_R1.H2 := by
  intro h1 h2 c hl hm
  rcases Nat.lt_or_ge 250 c with h | h
  · exact h2 c h hm
  · exact h1 c hl h hm

end OMA.R_oeis_a212275_R1_H2_R1
