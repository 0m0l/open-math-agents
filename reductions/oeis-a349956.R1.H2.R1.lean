import OMAReductions.R_oeis_a349956_R1
import Mathlib

/-
  For each m ∈ {5, 65, 85} and every n with 150 < n ≤ 250, there is an explicit
  representation m n = m (x ^ 2 + 2 y ^ 2) + z ^ 4 + 4 w ^ 4. The leftover is the
  same claim for every such n > 250.
-/

namespace OMA.R_oeis_a349956_R1_H2_R1

private theorem exists_5_151 :
    ∃ x y z w : ℕ, 5 * 151 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 5, 1, 1, by norm_num⟩
private theorem exists_5_152 :
    ∃ x y z w : ℕ, 5 * 152 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 0, 0, by norm_num⟩
private theorem exists_5_153 :
    ∃ x y z w : ℕ, 5 * 153 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 0, 0, by norm_num⟩
private theorem exists_5_154 :
    ∃ x y z w : ℕ, 5 * 154 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 1, 1, by norm_num⟩
private theorem exists_5_155 :
    ∃ x y z w : ℕ, 5 * 155 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 3, 2, 2, by norm_num⟩
private theorem exists_5_156 :
    ∃ x y z w : ℕ, 5 * 156 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 2, 1, by norm_num⟩
private theorem exists_5_157 :
    ∃ x y z w : ℕ, 5 * 157 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 0, 1, 2, by norm_num⟩
private theorem exists_5_158 :
    ∃ x y z w : ℕ, 5 * 158 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 2, 3, 2, by norm_num⟩
private theorem exists_5_159 :
    ∃ x y z w : ℕ, 5 * 159 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 1, 1, 2, by norm_num⟩
private theorem exists_5_160 :
    ∃ x y z w : ℕ, 5 * 160 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 7, 1, 2, by norm_num⟩
private theorem exists_5_161 :
    ∃ x y z w : ℕ, 5 * 161 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 4, 1, 3, by norm_num⟩
private theorem exists_5_162 :
    ∃ x y z w : ℕ, 5 * 162 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 3, 0, 0, by norm_num⟩
private theorem exists_5_163 :
    ∃ x y z w : ℕ, 5 * 163 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 0, 0, by norm_num⟩
private theorem exists_5_164 :
    ∃ x y z w : ℕ, 5 * 164 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 0, 0, by norm_num⟩
private theorem exists_5_165 :
    ∃ x y z w : ℕ, 5 * 165 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 1, 1, by norm_num⟩
private theorem exists_5_166 :
    ∃ x y z w : ℕ, 5 * 166 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 0, 0, by norm_num⟩
private theorem exists_5_167 :
    ∃ x y z w : ℕ, 5 * 167 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 1, 1, by norm_num⟩
private theorem exists_5_168 :
    ∃ x y z w : ℕ, 5 * 168 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 2, 1, by norm_num⟩
private theorem exists_5_169 :
    ∃ x y z w : ℕ, 5 * 169 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 0, 0, by norm_num⟩
private theorem exists_5_170 :
    ∃ x y z w : ℕ, 5 * 170 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 1, by norm_num⟩
private theorem exists_5_171 :
    ∃ x y z w : ℕ, 5 * 171 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 0, 0, by norm_num⟩
private theorem exists_5_172 :
    ∃ x y z w : ℕ, 5 * 172 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 0, 0, by norm_num⟩
private theorem exists_5_173 :
    ∃ x y z w : ℕ, 5 * 173 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 1, 1, by norm_num⟩
private theorem exists_5_174 :
    ∃ x y z w : ℕ, 5 * 174 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 0, 5, 0, by norm_num⟩
private theorem exists_5_175 :
    ∃ x y z w : ℕ, 5 * 175 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 3, 1, 2, by norm_num⟩
private theorem exists_5_176 :
    ∃ x y z w : ℕ, 5 * 176 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 0, 0, by norm_num⟩
private theorem exists_5_177 :
    ∃ x y z w : ℕ, 5 * 177 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 0, 0, by norm_num⟩
private theorem exists_5_178 :
    ∃ x y z w : ℕ, 5 * 178 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 0, 0, by norm_num⟩
private theorem exists_5_179 :
    ∃ x y z w : ℕ, 5 * 179 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 0, 0, by norm_num⟩
private theorem exists_5_180 :
    ∃ x y z w : ℕ, 5 * 180 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 1, 1, by norm_num⟩
private theorem exists_5_181 :
    ∃ x y z w : ℕ, 5 * 181 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 2, 1, by norm_num⟩
private theorem exists_5_182 :
    ∃ x y z w : ℕ, 5 * 182 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 2, by norm_num⟩
private theorem exists_5_183 :
    ∃ x y z w : ℕ, 5 * 183 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 3, 1, 3, by norm_num⟩
private theorem exists_5_184 :
    ∃ x y z w : ℕ, 5 * 184 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 1, 2, by norm_num⟩
private theorem exists_5_185 :
    ∃ x y z w : ℕ, 5 * 185 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 1, 2, by norm_num⟩
private theorem exists_5_186 :
    ∃ x y z w : ℕ, 5 * 186 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 0, 1, 3, by norm_num⟩
private theorem exists_5_187 :
    ∃ x y z w : ℕ, 5 * 187 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 0, 0, by norm_num⟩
private theorem exists_5_188 :
    ∃ x y z w : ℕ, 5 * 188 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 1, 1, by norm_num⟩
private theorem exists_5_189 :
    ∃ x y z w : ℕ, 5 * 189 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 1, 2, by norm_num⟩
private theorem exists_5_190 :
    ∃ x y z w : ℕ, 5 * 190 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 1, 2, by norm_num⟩
private theorem exists_5_191 :
    ∃ x y z w : ℕ, 5 * 191 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 1, 2, by norm_num⟩
private theorem exists_5_192 :
    ∃ x y z w : ℕ, 5 * 192 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 0, 0, by norm_num⟩
private theorem exists_5_193 :
    ∃ x y z w : ℕ, 5 * 193 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 0, 0, by norm_num⟩
private theorem exists_5_194 :
    ∃ x y z w : ℕ, 5 * 194 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 0, 0, by norm_num⟩
private theorem exists_5_195 :
    ∃ x y z w : ℕ, 5 * 195 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 1, 1, by norm_num⟩
private theorem exists_5_196 :
    ∃ x y z w : ℕ, 5 * 196 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 0, 0, by norm_num⟩
private theorem exists_5_197 :
    ∃ x y z w : ℕ, 5 * 197 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 1, 1, by norm_num⟩
private theorem exists_5_198 :
    ∃ x y z w : ℕ, 5 * 198 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 0, 0, by norm_num⟩
private theorem exists_5_199 :
    ∃ x y z w : ℕ, 5 * 199 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 1, 1, by norm_num⟩
private theorem exists_5_200 :
    ∃ x y z w : ℕ, 5 * 200 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 10, 0, 0, by norm_num⟩
private theorem exists_5_201 :
    ∃ x y z w : ℕ, 5 * 201 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 0, 0, by norm_num⟩
private theorem exists_5_202 :
    ∃ x y z w : ℕ, 5 * 202 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 1, 1, by norm_num⟩
private theorem exists_5_203 :
    ∃ x y z w : ℕ, 5 * 203 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 2, 2, by norm_num⟩
private theorem exists_5_204 :
    ∃ x y z w : ℕ, 5 * 204 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 0, 0, by norm_num⟩
private theorem exists_5_205 :
    ∃ x y z w : ℕ, 5 * 205 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 1, 1, by norm_num⟩
private theorem exists_5_206 :
    ∃ x y z w : ℕ, 5 * 206 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 1, 2, by norm_num⟩
private theorem exists_5_207 :
    ∃ x y z w : ℕ, 5 * 207 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 1, 2, by norm_num⟩
private theorem exists_5_208 :
    ∃ x y z w : ℕ, 5 * 208 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 1, 1, 4, by norm_num⟩
private theorem exists_5_209 :
    ∃ x y z w : ℕ, 5 * 209 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 0, 0, by norm_num⟩
private theorem exists_5_210 :
    ∃ x y z w : ℕ, 5 * 210 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 1, 1, by norm_num⟩
private theorem exists_5_211 :
    ∃ x y z w : ℕ, 5 * 211 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 0, 0, by norm_num⟩
private theorem exists_5_212 :
    ∃ x y z w : ℕ, 5 * 212 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 1, 1, by norm_num⟩
private theorem exists_5_213 :
    ∃ x y z w : ℕ, 5 * 213 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 10, 1, 2, by norm_num⟩
private theorem exists_5_214 :
    ∃ x y z w : ℕ, 5 * 214 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 0, 0, by norm_num⟩
private theorem exists_5_215 :
    ∃ x y z w : ℕ, 5 * 215 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 1, 1, by norm_num⟩
private theorem exists_5_216 :
    ∃ x y z w : ℕ, 5 * 216 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 0, 0, by norm_num⟩
private theorem exists_5_217 :
    ∃ x y z w : ℕ, 5 * 217 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 1, 1, by norm_num⟩
private theorem exists_5_218 :
    ∃ x y z w : ℕ, 5 * 218 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 1, 3, by norm_num⟩
private theorem exists_5_219 :
    ∃ x y z w : ℕ, 5 * 219 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 0, 0, by norm_num⟩
private theorem exists_5_220 :
    ∃ x y z w : ℕ, 5 * 220 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 1, 1, by norm_num⟩
private theorem exists_5_221 :
    ∃ x y z w : ℕ, 5 * 221 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 0, 1, 4, by norm_num⟩
private theorem exists_5_222 :
    ∃ x y z w : ℕ, 5 * 222 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 1, 2, by norm_num⟩
private theorem exists_5_223 :
    ∃ x y z w : ℕ, 5 * 223 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 1, 1, 4, by norm_num⟩
private theorem exists_5_224 :
    ∃ x y z w : ℕ, 5 * 224 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 1, 2, by norm_num⟩
private theorem exists_5_225 :
    ∃ x y z w : ℕ, 5 * 225 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 0, 0, by norm_num⟩
private theorem exists_5_226 :
    ∃ x y z w : ℕ, 5 * 226 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 0, 0, by norm_num⟩
private theorem exists_5_227 :
    ∃ x y z w : ℕ, 5 * 227 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 1, 0, 0, by norm_num⟩
private theorem exists_5_228 :
    ∃ x y z w : ℕ, 5 * 228 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 4, 0, 0, by norm_num⟩
private theorem exists_5_229 :
    ∃ x y z w : ℕ, 5 * 229 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 4, 1, 1, by norm_num⟩
private theorem exists_5_230 :
    ∃ x y z w : ℕ, 5 * 230 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 0, 1, 4, by norm_num⟩
private theorem exists_5_231 :
    ∃ x y z w : ℕ, 5 * 231 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 1, 3, by norm_num⟩
private theorem exists_5_232 :
    ∃ x y z w : ℕ, 5 * 232 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 1, 2, by norm_num⟩
private theorem exists_5_233 :
    ∃ x y z w : ℕ, 5 * 233 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 0, 0, by norm_num⟩
private theorem exists_5_234 :
    ∃ x y z w : ℕ, 5 * 234 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 1, 1, by norm_num⟩
private theorem exists_5_235 :
    ∃ x y z w : ℕ, 5 * 235 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 2, 2, by norm_num⟩
private theorem exists_5_236 :
    ∃ x y z w : ℕ, 5 * 236 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 0, 0, by norm_num⟩
private theorem exists_5_237 :
    ∃ x y z w : ℕ, 5 * 237 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 1, 1, by norm_num⟩
private theorem exists_5_238 :
    ∃ x y z w : ℕ, 5 * 238 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 1, 2, by norm_num⟩
private theorem exists_5_239 :
    ∃ x y z w : ℕ, 5 * 239 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 1, 2, by norm_num⟩
private theorem exists_5_240 :
    ∃ x y z w : ℕ, 5 * 240 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 1, 1, 2, by norm_num⟩
private theorem exists_5_241 :
    ∃ x y z w : ℕ, 5 * 241 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 0, 0, by norm_num⟩
private theorem exists_5_242 :
    ∃ x y z w : ℕ, 5 * 242 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 7, 0, 0, by norm_num⟩
private theorem exists_5_243 :
    ∃ x y z w : ℕ, 5 * 243 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 0, 0, by norm_num⟩
private theorem exists_5_244 :
    ∃ x y z w : ℕ, 5 * 244 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 1, 1, by norm_num⟩
private theorem exists_5_245 :
    ∃ x y z w : ℕ, 5 * 245 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 2, 1, by norm_num⟩
private theorem exists_5_246 :
    ∃ x y z w : ℕ, 5 * 246 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 5, 0, 0, by norm_num⟩
private theorem exists_5_247 :
    ∃ x y z w : ℕ, 5 * 247 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 5, 1, 1, by norm_num⟩
private theorem exists_5_248 :
    ∃ x y z w : ℕ, 5 * 248 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 3, 1, 4, by norm_num⟩
private theorem exists_5_249 :
    ∃ x y z w : ℕ, 5 * 249 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 0, 0, by norm_num⟩
private theorem exists_5_250 :
    ∃ x y z w : ℕ, 5 * 250 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 1, 1, by norm_num⟩

private theorem exists_block_5_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_151
  · exact exists_5_152
  · exact exists_5_153
  · exact exists_5_154
  · exact exists_5_155
  · exact exists_5_156
  · exact exists_5_157
  · exact exists_5_158
  · exact exists_5_159
  · exact exists_5_160
  · exact exists_5_161
  · exact exists_5_162
  · exact exists_5_163
  · exact exists_5_164
  · exact exists_5_165
  · exact exists_5_166
  · exact exists_5_167
  · exact exists_5_168
  · exact exists_5_169
  · exact exists_5_170
private theorem exists_block_5_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_171
  · exact exists_5_172
  · exact exists_5_173
  · exact exists_5_174
  · exact exists_5_175
  · exact exists_5_176
  · exact exists_5_177
  · exact exists_5_178
  · exact exists_5_179
  · exact exists_5_180
  · exact exists_5_181
  · exact exists_5_182
  · exact exists_5_183
  · exact exists_5_184
  · exact exists_5_185
  · exact exists_5_186
  · exact exists_5_187
  · exact exists_5_188
  · exact exists_5_189
  · exact exists_5_190
private theorem exists_block_5_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_191
  · exact exists_5_192
  · exact exists_5_193
  · exact exists_5_194
  · exact exists_5_195
  · exact exists_5_196
  · exact exists_5_197
  · exact exists_5_198
  · exact exists_5_199
  · exact exists_5_200
  · exact exists_5_201
  · exact exists_5_202
  · exact exists_5_203
  · exact exists_5_204
  · exact exists_5_205
  · exact exists_5_206
  · exact exists_5_207
  · exact exists_5_208
  · exact exists_5_209
  · exact exists_5_210
private theorem exists_block_5_211_230 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 230) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_211
  · exact exists_5_212
  · exact exists_5_213
  · exact exists_5_214
  · exact exists_5_215
  · exact exists_5_216
  · exact exists_5_217
  · exact exists_5_218
  · exact exists_5_219
  · exact exists_5_220
  · exact exists_5_221
  · exact exists_5_222
  · exact exists_5_223
  · exact exists_5_224
  · exact exists_5_225
  · exact exists_5_226
  · exact exists_5_227
  · exact exists_5_228
  · exact exists_5_229
  · exact exists_5_230
private theorem exists_block_5_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_231
  · exact exists_5_232
  · exact exists_5_233
  · exact exists_5_234
  · exact exists_5_235
  · exact exists_5_236
  · exact exists_5_237
  · exact exists_5_238
  · exact exists_5_239
  · exact exists_5_240
  · exact exists_5_241
  · exact exists_5_242
  · exact exists_5_243
  · exact exists_5_244
  · exact exists_5_245
  · exact exists_5_246
  · exact exists_5_247
  · exact exists_5_248
  · exact exists_5_249
  · exact exists_5_250

private theorem exists_of_range_5 (n : ℕ) (hn : 150 < n) (hN : n ≤ 250) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 151 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 250 := hN
  rcases Nat.lt_or_ge n 171 with hcut5_171 | hcut5_171
  · exact exists_block_5_151_170 n hlo (Nat.lt_succ_iff.mp hcut5_171)
  rcases Nat.lt_or_ge n 191 with hcut5_191 | hcut5_191
  · exact exists_block_5_171_190 n hcut5_171 (Nat.lt_succ_iff.mp hcut5_191)
  rcases Nat.lt_or_ge n 211 with hcut5_211 | hcut5_211
  · exact exists_block_5_191_210 n hcut5_191 (Nat.lt_succ_iff.mp hcut5_211)
  rcases Nat.lt_or_ge n 231 with hcut5_231 | hcut5_231
  · exact exists_block_5_211_230 n hcut5_211 (Nat.lt_succ_iff.mp hcut5_231)
  exact exists_block_5_231_250 n hcut5_231 hhi

private theorem exists_65_151 :
    ∃ x y z w : ℕ, 65 * 151 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 5, 1, 2, by norm_num⟩
private theorem exists_65_152 :
    ∃ x y z w : ℕ, 65 * 152 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 0, 0, by norm_num⟩
private theorem exists_65_153 :
    ∃ x y z w : ℕ, 65 * 153 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 0, 0, by norm_num⟩
private theorem exists_65_154 :
    ∃ x y z w : ℕ, 65 * 154 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 1, 2, by norm_num⟩
private theorem exists_65_155 :
    ∃ x y z w : ℕ, 65 * 155 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 5, 1, 3, by norm_num⟩
private theorem exists_65_156 :
    ∃ x y z w : ℕ, 65 * 156 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 6, 2, 6, by norm_num⟩
private theorem exists_65_157 :
    ∃ x y z w : ℕ, 65 * 157 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 1, 3, by norm_num⟩
private theorem exists_65_158 :
    ∃ x y z w : ℕ, 65 * 158 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 1, 3, by norm_num⟩
private theorem exists_65_159 :
    ∃ x y z w : ℕ, 65 * 159 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 1, 2, 7, by norm_num⟩
private theorem exists_65_160 :
    ∃ x y z w : ℕ, 65 * 160 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 0, 2, 4, by norm_num⟩
private theorem exists_65_161 :
    ∃ x y z w : ℕ, 65 * 161 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 0, 2, 6, by norm_num⟩
private theorem exists_65_162 :
    ∃ x y z w : ℕ, 65 * 162 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 3, 0, 0, by norm_num⟩
private theorem exists_65_163 :
    ∃ x y z w : ℕ, 65 * 163 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 0, 0, by norm_num⟩
private theorem exists_65_164 :
    ∃ x y z w : ℕ, 65 * 164 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 0, 0, by norm_num⟩
private theorem exists_65_165 :
    ∃ x y z w : ℕ, 65 * 165 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 1, 2, by norm_num⟩
private theorem exists_65_166 :
    ∃ x y z w : ℕ, 65 * 166 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 0, 0, by norm_num⟩
private theorem exists_65_167 :
    ∃ x y z w : ℕ, 65 * 167 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 1, 2, by norm_num⟩
private theorem exists_65_168 :
    ∃ x y z w : ℕ, 65 * 168 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 1, 3, by norm_num⟩
private theorem exists_65_169 :
    ∃ x y z w : ℕ, 65 * 169 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 0, 0, by norm_num⟩
private theorem exists_65_170 :
    ∃ x y z w : ℕ, 65 * 170 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 2, by norm_num⟩
private theorem exists_65_171 :
    ∃ x y z w : ℕ, 65 * 171 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 0, 0, by norm_num⟩
private theorem exists_65_172 :
    ∃ x y z w : ℕ, 65 * 172 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 0, 0, by norm_num⟩
private theorem exists_65_173 :
    ∃ x y z w : ℕ, 65 * 173 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 1, 2, by norm_num⟩
private theorem exists_65_174 :
    ∃ x y z w : ℕ, 65 * 174 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 3, by norm_num⟩
private theorem exists_65_175 :
    ∃ x y z w : ℕ, 65 * 175 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 1, 2, 7, by norm_num⟩
private theorem exists_65_176 :
    ∃ x y z w : ℕ, 65 * 176 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 0, 0, by norm_num⟩
private theorem exists_65_177 :
    ∃ x y z w : ℕ, 65 * 177 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 0, 0, by norm_num⟩
private theorem exists_65_178 :
    ∃ x y z w : ℕ, 65 * 178 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 0, 0, by norm_num⟩
private theorem exists_65_179 :
    ∃ x y z w : ℕ, 65 * 179 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 0, 0, by norm_num⟩
private theorem exists_65_180 :
    ∃ x y z w : ℕ, 65 * 180 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 1, 2, by norm_num⟩
private theorem exists_65_181 :
    ∃ x y z w : ℕ, 65 * 181 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 1, 3, by norm_num⟩
private theorem exists_65_182 :
    ∃ x y z w : ℕ, 65 * 182 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 1, 3, by norm_num⟩
private theorem exists_65_183 :
    ∃ x y z w : ℕ, 65 * 183 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 1, 3, by norm_num⟩
private theorem exists_65_184 :
    ∃ x y z w : ℕ, 65 * 184 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 1, 3, by norm_num⟩
private theorem exists_65_185 :
    ∃ x y z w : ℕ, 65 * 185 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 2, 4, by norm_num⟩
private theorem exists_65_186 :
    ∃ x y z w : ℕ, 65 * 186 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 1, 2, 7, by norm_num⟩
private theorem exists_65_187 :
    ∃ x y z w : ℕ, 65 * 187 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 0, 0, by norm_num⟩
private theorem exists_65_188 :
    ∃ x y z w : ℕ, 65 * 188 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 1, 2, by norm_num⟩
private theorem exists_65_189 :
    ∃ x y z w : ℕ, 65 * 189 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 4, 2, 7, by norm_num⟩
private theorem exists_65_190 :
    ∃ x y z w : ℕ, 65 * 190 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 4, 3, 7, by norm_num⟩
private theorem exists_65_191 :
    ∃ x y z w : ℕ, 65 * 191 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 3, 2, 7, by norm_num⟩
private theorem exists_65_192 :
    ∃ x y z w : ℕ, 65 * 192 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 0, 0, by norm_num⟩
private theorem exists_65_193 :
    ∃ x y z w : ℕ, 65 * 193 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 0, 0, by norm_num⟩
private theorem exists_65_194 :
    ∃ x y z w : ℕ, 65 * 194 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 0, 0, by norm_num⟩
private theorem exists_65_195 :
    ∃ x y z w : ℕ, 65 * 195 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 1, 2, by norm_num⟩
private theorem exists_65_196 :
    ∃ x y z w : ℕ, 65 * 196 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 0, 0, by norm_num⟩
private theorem exists_65_197 :
    ∃ x y z w : ℕ, 65 * 197 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 1, 2, by norm_num⟩
private theorem exists_65_198 :
    ∃ x y z w : ℕ, 65 * 198 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 0, 0, by norm_num⟩
private theorem exists_65_199 :
    ∃ x y z w : ℕ, 65 * 199 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 1, 2, by norm_num⟩
private theorem exists_65_200 :
    ∃ x y z w : ℕ, 65 * 200 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 10, 0, 0, by norm_num⟩
private theorem exists_65_201 :
    ∃ x y z w : ℕ, 65 * 201 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 0, 0, by norm_num⟩
private theorem exists_65_202 :
    ∃ x y z w : ℕ, 65 * 202 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 1, 2, by norm_num⟩
private theorem exists_65_203 :
    ∃ x y z w : ℕ, 65 * 203 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 1, 3, by norm_num⟩
private theorem exists_65_204 :
    ∃ x y z w : ℕ, 65 * 204 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 0, 0, by norm_num⟩
private theorem exists_65_205 :
    ∃ x y z w : ℕ, 65 * 205 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 1, 2, by norm_num⟩
private theorem exists_65_206 :
    ∃ x y z w : ℕ, 65 * 206 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 1, 3, by norm_num⟩
private theorem exists_65_207 :
    ∃ x y z w : ℕ, 65 * 207 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 5, 2, 7, by norm_num⟩
private theorem exists_65_208 :
    ∃ x y z w : ℕ, 65 * 208 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 2, 4, by norm_num⟩
private theorem exists_65_209 :
    ∃ x y z w : ℕ, 65 * 209 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 0, 0, by norm_num⟩
private theorem exists_65_210 :
    ∃ x y z w : ℕ, 65 * 210 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 1, 2, by norm_num⟩
private theorem exists_65_211 :
    ∃ x y z w : ℕ, 65 * 211 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 0, 0, by norm_num⟩
private theorem exists_65_212 :
    ∃ x y z w : ℕ, 65 * 212 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 1, 2, by norm_num⟩
private theorem exists_65_213 :
    ∃ x y z w : ℕ, 65 * 213 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 3, 4, by norm_num⟩
private theorem exists_65_214 :
    ∃ x y z w : ℕ, 65 * 214 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 0, 0, by norm_num⟩
private theorem exists_65_215 :
    ∃ x y z w : ℕ, 65 * 215 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 1, 2, by norm_num⟩
private theorem exists_65_216 :
    ∃ x y z w : ℕ, 65 * 216 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 0, 0, by norm_num⟩
private theorem exists_65_217 :
    ∃ x y z w : ℕ, 65 * 217 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 1, 2, by norm_num⟩
private theorem exists_65_218 :
    ∃ x y z w : ℕ, 65 * 218 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 3, 4, by norm_num⟩
private theorem exists_65_219 :
    ∃ x y z w : ℕ, 65 * 219 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 0, 0, by norm_num⟩
private theorem exists_65_220 :
    ∃ x y z w : ℕ, 65 * 220 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 1, 2, by norm_num⟩
private theorem exists_65_221 :
    ∃ x y z w : ℕ, 65 * 221 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 1, 3, by norm_num⟩
private theorem exists_65_222 :
    ∃ x y z w : ℕ, 65 * 222 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 6, 3, 7, by norm_num⟩
private theorem exists_65_223 :
    ∃ x y z w : ℕ, 65 * 223 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 5, 2, 7, by norm_num⟩
private theorem exists_65_224 :
    ∃ x y z w : ℕ, 65 * 224 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 1, 3, by norm_num⟩
private theorem exists_65_225 :
    ∃ x y z w : ℕ, 65 * 225 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 0, 0, by norm_num⟩
private theorem exists_65_226 :
    ∃ x y z w : ℕ, 65 * 226 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 0, 0, by norm_num⟩
private theorem exists_65_227 :
    ∃ x y z w : ℕ, 65 * 227 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 1, 0, 0, by norm_num⟩
private theorem exists_65_228 :
    ∃ x y z w : ℕ, 65 * 228 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 4, 0, 0, by norm_num⟩
private theorem exists_65_229 :
    ∃ x y z w : ℕ, 65 * 229 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 4, 1, 2, by norm_num⟩
private theorem exists_65_230 :
    ∃ x y z w : ℕ, 65 * 230 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 1, 3, by norm_num⟩
private theorem exists_65_231 :
    ∃ x y z w : ℕ, 65 * 231 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 1, 3, by norm_num⟩
private theorem exists_65_232 :
    ∃ x y z w : ℕ, 65 * 232 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 1, 1, 3, by norm_num⟩
private theorem exists_65_233 :
    ∃ x y z w : ℕ, 65 * 233 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 0, 0, by norm_num⟩
private theorem exists_65_234 :
    ∃ x y z w : ℕ, 65 * 234 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 1, 2, by norm_num⟩
private theorem exists_65_235 :
    ∃ x y z w : ℕ, 65 * 235 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 2, 4, by norm_num⟩
private theorem exists_65_236 :
    ∃ x y z w : ℕ, 65 * 236 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 0, 0, by norm_num⟩
private theorem exists_65_237 :
    ∃ x y z w : ℕ, 65 * 237 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 1, 2, by norm_num⟩
private theorem exists_65_238 :
    ∃ x y z w : ℕ, 65 * 238 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 1, 3, by norm_num⟩
private theorem exists_65_239 :
    ∃ x y z w : ℕ, 65 * 239 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 6, 1, by norm_num⟩
private theorem exists_65_240 :
    ∃ x y z w : ℕ, 65 * 240 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 4, 1, by norm_num⟩
private theorem exists_65_241 :
    ∃ x y z w : ℕ, 65 * 241 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 0, 0, by norm_num⟩
private theorem exists_65_242 :
    ∃ x y z w : ℕ, 65 * 242 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 7, 0, 0, by norm_num⟩
private theorem exists_65_243 :
    ∃ x y z w : ℕ, 65 * 243 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 0, 0, by norm_num⟩
private theorem exists_65_244 :
    ∃ x y z w : ℕ, 65 * 244 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 1, 2, by norm_num⟩
private theorem exists_65_245 :
    ∃ x y z w : ℕ, 65 * 245 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 6, 2, 7, by norm_num⟩
private theorem exists_65_246 :
    ∃ x y z w : ℕ, 65 * 246 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 5, 0, 0, by norm_num⟩
private theorem exists_65_247 :
    ∃ x y z w : ℕ, 65 * 247 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 5, 1, 2, by norm_num⟩
private theorem exists_65_248 :
    ∃ x y z w : ℕ, 65 * 248 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 1, 3, by norm_num⟩
private theorem exists_65_249 :
    ∃ x y z w : ℕ, 65 * 249 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 0, 0, by norm_num⟩
private theorem exists_65_250 :
    ∃ x y z w : ℕ, 65 * 250 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 1, 2, by norm_num⟩

private theorem exists_block_65_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_151
  · exact exists_65_152
  · exact exists_65_153
  · exact exists_65_154
  · exact exists_65_155
  · exact exists_65_156
  · exact exists_65_157
  · exact exists_65_158
  · exact exists_65_159
  · exact exists_65_160
  · exact exists_65_161
  · exact exists_65_162
  · exact exists_65_163
  · exact exists_65_164
  · exact exists_65_165
  · exact exists_65_166
  · exact exists_65_167
  · exact exists_65_168
  · exact exists_65_169
  · exact exists_65_170
private theorem exists_block_65_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_171
  · exact exists_65_172
  · exact exists_65_173
  · exact exists_65_174
  · exact exists_65_175
  · exact exists_65_176
  · exact exists_65_177
  · exact exists_65_178
  · exact exists_65_179
  · exact exists_65_180
  · exact exists_65_181
  · exact exists_65_182
  · exact exists_65_183
  · exact exists_65_184
  · exact exists_65_185
  · exact exists_65_186
  · exact exists_65_187
  · exact exists_65_188
  · exact exists_65_189
  · exact exists_65_190
private theorem exists_block_65_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_191
  · exact exists_65_192
  · exact exists_65_193
  · exact exists_65_194
  · exact exists_65_195
  · exact exists_65_196
  · exact exists_65_197
  · exact exists_65_198
  · exact exists_65_199
  · exact exists_65_200
  · exact exists_65_201
  · exact exists_65_202
  · exact exists_65_203
  · exact exists_65_204
  · exact exists_65_205
  · exact exists_65_206
  · exact exists_65_207
  · exact exists_65_208
  · exact exists_65_209
  · exact exists_65_210
private theorem exists_block_65_211_230 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 230) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_211
  · exact exists_65_212
  · exact exists_65_213
  · exact exists_65_214
  · exact exists_65_215
  · exact exists_65_216
  · exact exists_65_217
  · exact exists_65_218
  · exact exists_65_219
  · exact exists_65_220
  · exact exists_65_221
  · exact exists_65_222
  · exact exists_65_223
  · exact exists_65_224
  · exact exists_65_225
  · exact exists_65_226
  · exact exists_65_227
  · exact exists_65_228
  · exact exists_65_229
  · exact exists_65_230
private theorem exists_block_65_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_231
  · exact exists_65_232
  · exact exists_65_233
  · exact exists_65_234
  · exact exists_65_235
  · exact exists_65_236
  · exact exists_65_237
  · exact exists_65_238
  · exact exists_65_239
  · exact exists_65_240
  · exact exists_65_241
  · exact exists_65_242
  · exact exists_65_243
  · exact exists_65_244
  · exact exists_65_245
  · exact exists_65_246
  · exact exists_65_247
  · exact exists_65_248
  · exact exists_65_249
  · exact exists_65_250

private theorem exists_of_range_65 (n : ℕ) (hn : 150 < n) (hN : n ≤ 250) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 151 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 250 := hN
  rcases Nat.lt_or_ge n 171 with hcut65_171 | hcut65_171
  · exact exists_block_65_151_170 n hlo (Nat.lt_succ_iff.mp hcut65_171)
  rcases Nat.lt_or_ge n 191 with hcut65_191 | hcut65_191
  · exact exists_block_65_171_190 n hcut65_171 (Nat.lt_succ_iff.mp hcut65_191)
  rcases Nat.lt_or_ge n 211 with hcut65_211 | hcut65_211
  · exact exists_block_65_191_210 n hcut65_191 (Nat.lt_succ_iff.mp hcut65_211)
  rcases Nat.lt_or_ge n 231 with hcut65_231 | hcut65_231
  · exact exists_block_65_211_230 n hcut65_211 (Nat.lt_succ_iff.mp hcut65_231)
  exact exists_block_65_231_250 n hcut65_231 hhi

private theorem exists_85_151 :
    ∃ x y z w : ℕ, 85 * 151 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 1, 1, 7, by norm_num⟩
private theorem exists_85_152 :
    ∃ x y z w : ℕ, 85 * 152 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 0, 0, by norm_num⟩
private theorem exists_85_153 :
    ∃ x y z w : ℕ, 85 * 153 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 0, 0, by norm_num⟩
private theorem exists_85_154 :
    ∃ x y z w : ℕ, 85 * 154 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 4, 1, 7, by norm_num⟩
private theorem exists_85_155 :
    ∃ x y z w : ℕ, 85 * 155 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 3, 6, 2, by norm_num⟩
private theorem exists_85_156 :
    ∃ x y z w : ℕ, 85 * 156 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 3, 1, 7, by norm_num⟩
private theorem exists_85_157 :
    ∃ x y z w : ℕ, 85 * 157 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 4, 1, 6, by norm_num⟩
private theorem exists_85_158 :
    ∃ x y z w : ℕ, 85 * 158 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 6, 1, 6, by norm_num⟩
private theorem exists_85_159 :
    ∃ x y z w : ℕ, 85 * 159 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 7, 1, 6, by norm_num⟩
private theorem exists_85_160 :
    ∃ x y z w : ℕ, 85 * 160 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 3, 1, 6, by norm_num⟩
private theorem exists_85_161 :
    ∃ x y z w : ℕ, 85 * 161 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 0, 1, 6, by norm_num⟩
private theorem exists_85_162 :
    ∃ x y z w : ℕ, 85 * 162 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 3, 0, 0, by norm_num⟩
private theorem exists_85_163 :
    ∃ x y z w : ℕ, 85 * 163 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 0, 0, by norm_num⟩
private theorem exists_85_164 :
    ∃ x y z w : ℕ, 85 * 164 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 0, 0, by norm_num⟩
private theorem exists_85_165 :
    ∃ x y z w : ℕ, 85 * 165 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 8, 3, 1, by norm_num⟩
private theorem exists_85_166 :
    ∃ x y z w : ℕ, 85 * 166 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 0, 0, by norm_num⟩
private theorem exists_85_167 :
    ∃ x y z w : ℕ, 85 * 167 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 3, 1, 7, by norm_num⟩
private theorem exists_85_168 :
    ∃ x y z w : ℕ, 85 * 168 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 7, 1, 6, by norm_num⟩
private theorem exists_85_169 :
    ∃ x y z w : ℕ, 85 * 169 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 0, 0, by norm_num⟩
private theorem exists_85_170 :
    ∃ x y z w : ℕ, 85 * 170 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 2, 1, 7, by norm_num⟩
private theorem exists_85_171 :
    ∃ x y z w : ℕ, 85 * 171 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 0, 0, by norm_num⟩
private theorem exists_85_172 :
    ∃ x y z w : ℕ, 85 * 172 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 0, 0, by norm_num⟩
private theorem exists_85_173 :
    ∃ x y z w : ℕ, 85 * 173 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 2, 3, by norm_num⟩
private theorem exists_85_174 :
    ∃ x y z w : ℕ, 85 * 174 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 4, 1, 6, by norm_num⟩
private theorem exists_85_175 :
    ∃ x y z w : ℕ, 85 * 175 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 5, 1, 6, by norm_num⟩
private theorem exists_85_176 :
    ∃ x y z w : ℕ, 85 * 176 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 0, 0, by norm_num⟩
private theorem exists_85_177 :
    ∃ x y z w : ℕ, 85 * 177 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 0, 0, by norm_num⟩
private theorem exists_85_178 :
    ∃ x y z w : ℕ, 85 * 178 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 0, 0, by norm_num⟩
private theorem exists_85_179 :
    ∃ x y z w : ℕ, 85 * 179 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 0, 0, by norm_num⟩
private theorem exists_85_180 :
    ∃ x y z w : ℕ, 85 * 180 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 3, 1, 7, by norm_num⟩
private theorem exists_85_181 :
    ∃ x y z w : ℕ, 85 * 181 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 4, 1, 7, by norm_num⟩
private theorem exists_85_182 :
    ∃ x y z w : ℕ, 85 * 182 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 0, 1, 6, by norm_num⟩
private theorem exists_85_183 :
    ∃ x y z w : ℕ, 85 * 183 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 2, 3, by norm_num⟩
private theorem exists_85_184 :
    ∃ x y z w : ℕ, 85 * 184 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 1, 1, 6, by norm_num⟩
private theorem exists_85_185 :
    ∃ x y z w : ℕ, 85 * 185 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 2, 1, 7, by norm_num⟩
private theorem exists_85_186 :
    ∃ x y z w : ℕ, 85 * 186 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 6, 1, 7, by norm_num⟩
private theorem exists_85_187 :
    ∃ x y z w : ℕ, 85 * 187 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 0, 0, by norm_num⟩
private theorem exists_85_188 :
    ∃ x y z w : ℕ, 85 * 188 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 5, 1, 7, by norm_num⟩
private theorem exists_85_189 :
    ∃ x y z w : ℕ, 85 * 189 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 8, 1, 6, by norm_num⟩
private theorem exists_85_190 :
    ∃ x y z w : ℕ, 85 * 190 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 2, 1, 6, by norm_num⟩
private theorem exists_85_191 :
    ∃ x y z w : ℕ, 85 * 191 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 2, 3, by norm_num⟩
private theorem exists_85_192 :
    ∃ x y z w : ℕ, 85 * 192 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 0, 0, by norm_num⟩
private theorem exists_85_193 :
    ∃ x y z w : ℕ, 85 * 193 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 0, 0, by norm_num⟩
private theorem exists_85_194 :
    ∃ x y z w : ℕ, 85 * 194 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 0, 0, by norm_num⟩
private theorem exists_85_195 :
    ∃ x y z w : ℕ, 85 * 195 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 7, 1, 6, by norm_num⟩
private theorem exists_85_196 :
    ∃ x y z w : ℕ, 85 * 196 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 0, 0, by norm_num⟩
private theorem exists_85_197 :
    ∃ x y z w : ℕ, 85 * 197 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 6, 1, 6, by norm_num⟩
private theorem exists_85_198 :
    ∃ x y z w : ℕ, 85 * 198 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 0, 0, by norm_num⟩
private theorem exists_85_199 :
    ∃ x y z w : ℕ, 85 * 199 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 5, 1, 7, by norm_num⟩
private theorem exists_85_200 :
    ∃ x y z w : ℕ, 85 * 200 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 10, 0, 0, by norm_num⟩
private theorem exists_85_201 :
    ∃ x y z w : ℕ, 85 * 201 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 0, 0, by norm_num⟩
private theorem exists_85_202 :
    ∃ x y z w : ℕ, 85 * 202 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 2, 1, 7, by norm_num⟩
private theorem exists_85_203 :
    ∃ x y z w : ℕ, 85 * 203 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 3, 4, 6, by norm_num⟩
private theorem exists_85_204 :
    ∃ x y z w : ℕ, 85 * 204 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 0, 0, by norm_num⟩
private theorem exists_85_205 :
    ∃ x y z w : ℕ, 85 * 205 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 0, 1, 6, by norm_num⟩
private theorem exists_85_206 :
    ∃ x y z w : ℕ, 85 * 206 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 3, 4, by norm_num⟩
private theorem exists_85_207 :
    ∃ x y z w : ℕ, 85 * 207 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 1, 1, 6, by norm_num⟩
private theorem exists_85_208 :
    ∃ x y z w : ℕ, 85 * 208 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 7, 1, 6, by norm_num⟩
private theorem exists_85_209 :
    ∃ x y z w : ℕ, 85 * 209 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 0, 0, by norm_num⟩
private theorem exists_85_210 :
    ∃ x y z w : ℕ, 85 * 210 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨5, 6, 1, 7, by norm_num⟩
private theorem exists_85_211 :
    ∃ x y z w : ℕ, 85 * 211 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 9, 0, 0, by norm_num⟩
private theorem exists_85_212 :
    ∃ x y z w : ℕ, 85 * 212 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 3, 1, 7, by norm_num⟩
private theorem exists_85_213 :
    ∃ x y z w : ℕ, 85 * 213 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 2, 1, 6, by norm_num⟩
private theorem exists_85_214 :
    ∃ x y z w : ℕ, 85 * 214 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 0, 0, by norm_num⟩
private theorem exists_85_215 :
    ∃ x y z w : ℕ, 85 * 215 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 1, 1, 7, by norm_num⟩
private theorem exists_85_216 :
    ∃ x y z w : ℕ, 85 * 216 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 0, 0, by norm_num⟩
private theorem exists_85_217 :
    ∃ x y z w : ℕ, 85 * 217 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 3, 1, by norm_num⟩
private theorem exists_85_218 :
    ∃ x y z w : ℕ, 85 * 218 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 3, 2, 3, by norm_num⟩
private theorem exists_85_219 :
    ∃ x y z w : ℕ, 85 * 219 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 0, 0, by norm_num⟩
private theorem exists_85_220 :
    ∃ x y z w : ℕ, 85 * 220 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 7, 1, 7, by norm_num⟩
private theorem exists_85_221 :
    ∃ x y z w : ℕ, 85 * 221 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 2, 1, 7, by norm_num⟩
private theorem exists_85_222 :
    ∃ x y z w : ℕ, 85 * 222 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 3, 4, by norm_num⟩
private theorem exists_85_223 :
    ∃ x y z w : ℕ, 85 * 223 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 3, 1, 6, by norm_num⟩
private theorem exists_85_224 :
    ∃ x y z w : ℕ, 85 * 224 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 1, 6, by norm_num⟩
private theorem exists_85_225 :
    ∃ x y z w : ℕ, 85 * 225 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 0, 0, by norm_num⟩
private theorem exists_85_226 :
    ∃ x y z w : ℕ, 85 * 226 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 0, 0, by norm_num⟩
private theorem exists_85_227 :
    ∃ x y z w : ℕ, 85 * 227 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 1, 0, 0, by norm_num⟩
private theorem exists_85_228 :
    ∃ x y z w : ℕ, 85 * 228 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 4, 0, 0, by norm_num⟩
private theorem exists_85_229 :
    ∃ x y z w : ℕ, 85 * 229 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 2, 3, by norm_num⟩
private theorem exists_85_230 :
    ∃ x y z w : ℕ, 85 * 230 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 6, by norm_num⟩
private theorem exists_85_231 :
    ∃ x y z w : ℕ, 85 * 231 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 3, 1, 7, by norm_num⟩
private theorem exists_85_232 :
    ∃ x y z w : ℕ, 85 * 232 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 1, 6, by norm_num⟩
private theorem exists_85_233 :
    ∃ x y z w : ℕ, 85 * 233 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 2, 0, 0, by norm_num⟩
private theorem exists_85_234 :
    ∃ x y z w : ℕ, 85 * 234 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 0, 1, 7, by norm_num⟩
private theorem exists_85_235 :
    ∃ x y z w : ℕ, 85 * 235 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 4, 6, by norm_num⟩
private theorem exists_85_236 :
    ∃ x y z w : ℕ, 85 * 236 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 0, 0, by norm_num⟩
private theorem exists_85_237 :
    ∃ x y z w : ℕ, 85 * 237 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 4, 1, 6, by norm_num⟩
private theorem exists_85_238 :
    ∃ x y z w : ℕ, 85 * 238 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 1, 6, by norm_num⟩
private theorem exists_85_239 :
    ∃ x y z w : ℕ, 85 * 239 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 9, 1, 6, by norm_num⟩
private theorem exists_85_240 :
    ∃ x y z w : ℕ, 85 * 240 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 7, 1, 6, by norm_num⟩
private theorem exists_85_241 :
    ∃ x y z w : ℕ, 85 * 241 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 0, 0, by norm_num⟩
private theorem exists_85_242 :
    ∃ x y z w : ℕ, 85 * 242 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 7, 0, 0, by norm_num⟩
private theorem exists_85_243 :
    ∃ x y z w : ℕ, 85 * 243 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 0, 0, by norm_num⟩
private theorem exists_85_244 :
    ∃ x y z w : ℕ, 85 * 244 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 5, 1, 7, by norm_num⟩
private theorem exists_85_245 :
    ∃ x y z w : ℕ, 85 * 245 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 4, 1, 7, by norm_num⟩
private theorem exists_85_246 :
    ∃ x y z w : ℕ, 85 * 246 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 5, 0, 0, by norm_num⟩
private theorem exists_85_247 :
    ∃ x y z w : ℕ, 85 * 247 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 7, 1, 7, by norm_num⟩
private theorem exists_85_248 :
    ∃ x y z w : ℕ, 85 * 248 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 3, 1, 6, by norm_num⟩
private theorem exists_85_249 :
    ∃ x y z w : ℕ, 85 * 249 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 0, 0, by norm_num⟩
private theorem exists_85_250 :
    ∃ x y z w : ℕ, 85 * 250 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 8, 1, 7, by norm_num⟩

private theorem exists_block_85_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_151
  · exact exists_85_152
  · exact exists_85_153
  · exact exists_85_154
  · exact exists_85_155
  · exact exists_85_156
  · exact exists_85_157
  · exact exists_85_158
  · exact exists_85_159
  · exact exists_85_160
  · exact exists_85_161
  · exact exists_85_162
  · exact exists_85_163
  · exact exists_85_164
  · exact exists_85_165
  · exact exists_85_166
  · exact exists_85_167
  · exact exists_85_168
  · exact exists_85_169
  · exact exists_85_170
private theorem exists_block_85_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_171
  · exact exists_85_172
  · exact exists_85_173
  · exact exists_85_174
  · exact exists_85_175
  · exact exists_85_176
  · exact exists_85_177
  · exact exists_85_178
  · exact exists_85_179
  · exact exists_85_180
  · exact exists_85_181
  · exact exists_85_182
  · exact exists_85_183
  · exact exists_85_184
  · exact exists_85_185
  · exact exists_85_186
  · exact exists_85_187
  · exact exists_85_188
  · exact exists_85_189
  · exact exists_85_190
private theorem exists_block_85_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_191
  · exact exists_85_192
  · exact exists_85_193
  · exact exists_85_194
  · exact exists_85_195
  · exact exists_85_196
  · exact exists_85_197
  · exact exists_85_198
  · exact exists_85_199
  · exact exists_85_200
  · exact exists_85_201
  · exact exists_85_202
  · exact exists_85_203
  · exact exists_85_204
  · exact exists_85_205
  · exact exists_85_206
  · exact exists_85_207
  · exact exists_85_208
  · exact exists_85_209
  · exact exists_85_210
private theorem exists_block_85_211_230 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 230) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_211
  · exact exists_85_212
  · exact exists_85_213
  · exact exists_85_214
  · exact exists_85_215
  · exact exists_85_216
  · exact exists_85_217
  · exact exists_85_218
  · exact exists_85_219
  · exact exists_85_220
  · exact exists_85_221
  · exact exists_85_222
  · exact exists_85_223
  · exact exists_85_224
  · exact exists_85_225
  · exact exists_85_226
  · exact exists_85_227
  · exact exists_85_228
  · exact exists_85_229
  · exact exists_85_230
private theorem exists_block_85_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_231
  · exact exists_85_232
  · exact exists_85_233
  · exact exists_85_234
  · exact exists_85_235
  · exact exists_85_236
  · exact exists_85_237
  · exact exists_85_238
  · exact exists_85_239
  · exact exists_85_240
  · exact exists_85_241
  · exact exists_85_242
  · exact exists_85_243
  · exact exists_85_244
  · exact exists_85_245
  · exact exists_85_246
  · exact exists_85_247
  · exact exists_85_248
  · exact exists_85_249
  · exact exists_85_250

private theorem exists_of_range_85 (n : ℕ) (hn : 150 < n) (hN : n ≤ 250) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 151 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 250 := hN
  rcases Nat.lt_or_ge n 171 with hcut85_171 | hcut85_171
  · exact exists_block_85_151_170 n hlo (Nat.lt_succ_iff.mp hcut85_171)
  rcases Nat.lt_or_ge n 191 with hcut85_191 | hcut85_191
  · exact exists_block_85_171_190 n hcut85_171 (Nat.lt_succ_iff.mp hcut85_191)
  rcases Nat.lt_or_ge n 211 with hcut85_211 | hcut85_211
  · exact exists_block_85_191_210 n hcut85_191 (Nat.lt_succ_iff.mp hcut85_211)
  rcases Nat.lt_or_ge n 231 with hcut85_231 | hcut85_231
  · exact exists_block_85_211_230 n hcut85_211 (Nat.lt_succ_iff.mp hcut85_231)
  exact exists_block_85_231_250 n hcut85_231 hhi

def H1 : Prop :=
  ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 150 < n → n ≤ 250 →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

def H2 : Prop :=
  ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 250 < n →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

theorem H1_holds : H1 := by
  intro m hm n hn hN
  rcases hm with rfl | rfl | rfl
  · exact exists_of_range_5 n hn hN
  · exact exists_of_range_65 n hn hN
  · exact exists_of_range_85 n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a349956_R1.H2 := by
  intro h1 h2 m hm n hn
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 m hm n h
  · exact h1 m hm n hn h

end OMA.R_oeis_a349956_R1_H2_R1
