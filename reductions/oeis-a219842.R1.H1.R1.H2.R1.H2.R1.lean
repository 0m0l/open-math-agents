import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1
import Mathlib

/-
  Every n with 172 ≤ n ≤ 321 satisfies oeis-a219842.
  The leftover is every 321 < n ≤ 100000000.
-/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1

private theorem exists_172 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 172 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 173 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 174 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 175 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 176 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 177 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 178 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 175, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 179 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 180 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 181 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 182 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 183 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 184 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 185 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 186 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 187 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 188 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 189 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 190 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 191 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 192 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 193 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 194 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 195 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 196 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 197 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 198 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 199 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 200 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 201 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 202 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 203 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 204 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 202, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 205 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 206 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 207 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 208 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 209 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 210 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 211 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 210, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 212 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 213 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 214 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 215 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 216 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 217 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 218 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 219 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 220 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 221 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 222 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 223 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 224 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 225 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 226 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 222, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 227 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 222, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 228 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 229 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 230 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 231 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 232 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 233 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 234 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 235 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 236 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 237 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 238 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 239 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 240 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 241 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 242 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 243 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 244 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 245 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 246 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 247 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 248 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 249 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 244, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 250 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 251 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 252 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 253 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 254 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 255 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 256 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 257 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 255, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 258 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 255, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 259 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 260 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 261 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 262 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 263 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨18, 245, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 264 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 265 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 266 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 267 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 268 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 264, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 269 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 270 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 266, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 271 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 272 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 273 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 274 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 275 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 276 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 277 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 278 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 279 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 280 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 281 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 282 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 283 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 284 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 285 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 286 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 287 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 288 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 289 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 290 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 288, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 291 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 292 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 293 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 294 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 295 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 296 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 297 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 298 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 285, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 299 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 300 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 301 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 302 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 303 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 304 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 305 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 306 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 307 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 308 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 305, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 309 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 308, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 310 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 311 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 312 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 306, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 313 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 314 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 315 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 316 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 315, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 317 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 318 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 319 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 315, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 320 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 314, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 321 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_172_191 (n : ℕ) (hlo : 172 ≤ n) (hhi : n ≤ 191) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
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
private theorem exists_block_192_211 (n : ℕ) (hlo : 192 ≤ n) (hhi : n ≤ 211) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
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
private theorem exists_block_212_231 (n : ℕ) (hlo : 212 ≤ n) (hhi : n ≤ 231) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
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
private theorem exists_block_232_251 (n : ℕ) (hlo : 232 ≤ n) (hhi : n ≤ 251) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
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
  · exact exists_251
private theorem exists_block_252_271 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 271) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
private theorem exists_block_272_291 (n : ℕ) (hlo : 272 ≤ n) (hhi : n ≤ 291) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
private theorem exists_block_292_311 (n : ℕ) (hlo : 292 ≤ n) (hhi : n ≤ 311) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
private theorem exists_block_312_321 (n : ℕ) (hlo : 312 ≤ n) (hhi : n ≤ 321) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321

private theorem exists_of_range (n : ℕ) (hn : 171 < n) (hN : n ≤ 321) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 192 with h192 | h192
  · exact exists_block_172_191 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h192)
  rcases Nat.lt_or_ge n 212 with h212 | h212
  · exact exists_block_192_211 n h192 (Nat.lt_succ_iff.mp h212)
  rcases Nat.lt_or_ge n 232 with h232 | h232
  · exact exists_block_212_231 n h212 (Nat.lt_succ_iff.mp h232)
  rcases Nat.lt_or_ge n 252 with h252 | h252
  · exact exists_block_232_251 n h232 (Nat.lt_succ_iff.mp h252)
  rcases Nat.lt_or_ge n 272 with h272 | h272
  · exact exists_block_252_271 n h252 (Nat.lt_succ_iff.mp h272)
  rcases Nat.lt_or_ge n 292 with h292 | h292
  · exact exists_block_272_291 n h272 (Nat.lt_succ_iff.mp h292)
  rcases Nat.lt_or_ge n 312 with h312 | h312
  · exact exists_block_292_311 n h292 (Nat.lt_succ_iff.mp h312)
  exact exists_block_312_321 n h312 hN

def H1 : Prop :=
  ∀ n : ℕ, 171 < n → n ≤ 321 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 321 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcap
  rcases Nat.lt_or_ge 321 n with h | h
  · exact h2 n h hcap
  · exact h1 n hn h

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1
