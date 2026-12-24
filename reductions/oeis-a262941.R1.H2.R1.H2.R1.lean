import OMAReductions.R_oeis_a262941_R1_H2_R1
import Mathlib

/-
  Every odd n with 201 ≤ n ≤ 500 satisfies oeis-a262941.R1.H2.R1.H2.
  The leftover is every odd n > 500.
-/

namespace OMA.R_oeis_a262941_R1_H2_R1_H2_R1

private theorem exists_201 (_ : Odd 201) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 201 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 202 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_203 (_ : Odd 203) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 203 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 204 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_205 (_ : Odd 205) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 205 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 206 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_207 (_ : Odd 207) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 207 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 9, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 208 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_209 (_ : Odd 209) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 209 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 210 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_211 (_ : Odd 211) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 211 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 212 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_213 (_ : Odd 213) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 213 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_214 (ho : Odd 214) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 214 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_215 (_ : Odd 215) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 215 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 216 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_217 (_ : Odd 217) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 217 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 218 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_219 (_ : Odd 219) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 219 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 220 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_221 (_ : Odd 221) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 221 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 222 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_223 (_ : Odd 223) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 223 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 224 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_225 (_ : Odd 225) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 225 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 226 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_227 (_ : Odd 227) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 227 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 2, 20, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 228 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_229 (_ : Odd 229) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 229 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 230 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_231 (_ : Odd 231) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 231 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 232 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_233 (_ : Odd 233) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 233 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 234 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_235 (_ : Odd 235) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 235 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 7, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 236 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_237 (_ : Odd 237) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 237 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 8, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 238 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_239 (_ : Odd 239) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 239 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 240 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_241 (_ : Odd 241) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 241 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 5, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 242 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_243 (_ : Odd 243) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 243 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 244 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_245 (_ : Odd 245) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 245 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 9, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 246 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_247 (_ : Odd 247) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 247 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 0, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 248 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_249 (_ : Odd 249) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 249 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 250 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_251 (_ : Odd 251) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 251 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 252 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_253 (_ : Odd 253) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 253 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 254 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_255 (_ : Odd 255) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 255 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 256 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_257 (_ : Odd 257) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 257 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 258 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_259 (_ : Odd 259) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 259 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 6, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 260 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_261 (_ : Odd 261) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 261 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 262 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_263 (_ : Odd 263) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 263 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 264 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_265 (_ : Odd 265) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 265 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 8, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 266 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_267 (_ : Odd 267) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 267 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 268 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_269 (_ : Odd 269) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 269 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 270 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_271 (_ : Odd 271) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 271 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_272 (ho : Odd 272) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 272 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_273 (_ : Odd 273) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 273 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 11, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 274 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_275 (_ : Odd 275) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 275 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 8, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 276 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_277 (_ : Odd 277) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 277 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 278 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_279 (_ : Odd 279) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 279 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 280 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_281 (_ : Odd 281) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 281 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 282 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_283 (_ : Odd 283) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 283 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 284 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_285 (_ : Odd 285) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 285 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 286 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_287 (_ : Odd 287) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 287 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 9, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 288 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_289 (_ : Odd 289) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 289 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 290 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_291 (_ : Odd 291) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 291 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 292 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_293 (_ : Odd 293) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 293 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 1, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 294 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_295 (_ : Odd 295) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 295 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 296 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_297 (_ : Odd 297) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 297 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 298 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_299 (_ : Odd 299) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 299 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 300 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_301 (_ : Odd 301) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 301 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 302 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_303 (_ : Odd 303) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 303 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 304 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_305 (_ : Odd 305) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 305 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 306 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_307 (_ : Odd 307) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 307 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 10, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 308 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_309 (_ : Odd 309) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 309 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 6, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 310 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_311 (_ : Odd 311) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 311 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 312 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_313 (_ : Odd 313) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 313 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 11, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 314 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_315 (_ : Odd 315) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 315 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 316 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_317 (_ : Odd 317) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 317 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 318 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_319 (_ : Odd 319) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 319 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 320 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_321 (_ : Odd 321) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 321 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 322 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_323 (_ : Odd 323) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 323 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 4, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 324 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_325 (_ : Odd 325) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 325 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 326 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_327 (_ : Odd 327) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 327 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 328 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_329 (_ : Odd 329) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 329 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 330 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_331 (_ : Odd 331) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 331 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 9, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 332 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_333 (_ : Odd 333) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 333 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 334 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_335 (_ : Odd 335) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 335 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 6, 19, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 336 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_337 (_ : Odd 337) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 337 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 338 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_339 (_ : Odd 339) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 339 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 340 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_341 (_ : Odd 341) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 341 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 2, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 342 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_343 (_ : Odd 343) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 343 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 344 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_345 (_ : Odd 345) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 345 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 3, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 346 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_347 (_ : Odd 347) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 347 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 348 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_349 (_ : Odd 349) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 349 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 350 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_351 (_ : Odd 351) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 351 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 352 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_353 (_ : Odd 353) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 353 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 354 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_355 (_ : Odd 355) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 355 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 356 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_357 (_ : Odd 357) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 357 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 358 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_359 (_ : Odd 359) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 359 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 360 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_361 (_ : Odd 361) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 361 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 362 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_363 (_ : Odd 363) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 363 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 11, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 364 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_365 (_ : Odd 365) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 365 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 2, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 366 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_367 (_ : Odd 367) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 367 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 368 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_369 (_ : Odd 369) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 369 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 370 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_371 (_ : Odd 371) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 371 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 372 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_373 (_ : Odd 373) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 373 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 374 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_375 (_ : Odd 375) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 375 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 376 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_377 (_ : Odd 377) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 377 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 5, 23, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 378 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_379 (_ : Odd 379) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 379 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 380 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_381 (_ : Odd 381) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 381 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 382 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_383 (_ : Odd 383) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 383 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 384 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_385 (_ : Odd 385) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 385 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 386 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_387 (_ : Odd 387) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 387 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 2, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 388 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_389 (_ : Odd 389) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 389 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 2, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 390 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_391 (_ : Odd 391) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 391 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 392 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_393 (_ : Odd 393) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 393 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 394 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_395 (_ : Odd 395) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 395 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 396 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_397 (_ : Odd 397) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 397 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 398 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_399 (_ : Odd 399) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 399 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 7, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 400 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_401 (_ : Odd 401) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 401 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 402 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_403 (_ : Odd 403) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 403 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 14, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 404 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_405 (_ : Odd 405) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 405 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 8, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 406 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_407 (_ : Odd 407) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 407 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 408 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_409 (_ : Odd 409) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 409 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 410 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_411 (_ : Odd 411) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 411 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 412 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_413 (_ : Odd 413) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 413 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 414 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_415 (_ : Odd 415) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 415 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 416 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_417 (_ : Odd 417) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 417 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 418 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_419 (_ : Odd 419) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 419 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 8, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 420 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_421 (_ : Odd 421) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 421 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 14, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 422 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_423 (_ : Odd 423) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 423 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 424 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_425 (_ : Odd 425) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 425 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 426 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_427 (_ : Odd 427) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 427 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 428 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_429 (_ : Odd 429) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 429 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 430 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_431 (_ : Odd 431) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 431 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 432 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_433 (_ : Odd 433) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 433 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 11, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 434 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_435 (_ : Odd 435) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 435 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 436 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_437 (_ : Odd 437) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 437 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 438 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_439 (_ : Odd 439) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 439 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 440 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_441 (_ : Odd 441) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 441 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 442 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_443 (_ : Odd 443) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 443 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 444 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_445 (_ : Odd 445) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 445 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 13, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 446 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_447 (_ : Odd 447) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 447 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 448 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_449 (_ : Odd 449) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 449 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 450 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_451 (_ : Odd 451) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 451 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 452 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_453 (_ : Odd 453) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 453 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 454 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_455 (_ : Odd 455) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 455 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 7, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 456 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_457 (_ : Odd 457) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 457 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 5, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 458 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_459 (_ : Odd 459) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 459 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 460 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_461 (_ : Odd 461) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 461 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 15, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 462 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_463 (_ : Odd 463) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 463 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 9, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 464 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_465 (_ : Odd 465) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 465 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 466 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_467 (_ : Odd 467) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 467 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 468 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_469 (_ : Odd 469) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 469 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 470 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_471 (_ : Odd 471) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 471 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 6, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 472 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_473 (_ : Odd 473) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 473 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 474 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_475 (_ : Odd 475) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 475 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 476 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_477 (_ : Odd 477) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 477 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 7, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 478 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_479 (_ : Odd 479) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 479 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 480 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_481 (_ : Odd 481) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 481 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 0, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 482 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_483 (_ : Odd 483) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 483 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 484 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_485 (_ : Odd 485) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 485 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 486 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_487 (_ : Odd 487) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 487 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 488 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_489 (_ : Odd 489) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 489 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 2, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 490 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_491 (_ : Odd 491) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 491 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 492 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_493 (_ : Odd 493) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 493 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 2, 9, 17, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 494 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_495 (_ : Odd 495) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 495 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 496 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_497 (_ : Odd 497) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 497 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 498 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_499 (_ : Odd 499) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 499 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 500 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd ho (by decide)
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_201 ho
  · exact exists_202 ho
  · exact exists_203 ho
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
  · exact exists_214 ho
  · exact exists_215 ho
  · exact exists_216 ho
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
  · exact exists_254 ho
  · exact exists_255 ho
  · exact exists_256 ho
  · exact exists_257 ho
  · exact exists_258 ho
  · exact exists_259 ho
  · exact exists_260 ho
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_261 ho
  · exact exists_262 ho
  · exact exists_263 ho
  · exact exists_264 ho
  · exact exists_265 ho
  · exact exists_266 ho
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
  · exact exists_274 ho
  · exact exists_275 ho
  · exact exists_276 ho
  · exact exists_277 ho
  · exact exists_278 ho
  · exact exists_279 ho
  · exact exists_280 ho
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_281 ho
  · exact exists_282 ho
  · exact exists_283 ho
  · exact exists_284 ho
  · exact exists_285 ho
  · exact exists_286 ho
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
  · exact exists_294 ho
  · exact exists_295 ho
  · exact exists_296 ho
  · exact exists_297 ho
  · exact exists_298 ho
  · exact exists_299 ho
  · exact exists_300 ho
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
  · exact exists_377 ho
  · exact exists_378 ho
  · exact exists_379 ho
  · exact exists_380 ho
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
  · exact exists_384 ho
  · exact exists_385 ho
  · exact exists_386 ho
  · exact exists_387 ho
  · exact exists_388 ho
  · exact exists_389 ho
  · exact exists_390 ho
  · exact exists_391 ho
  · exact exists_392 ho
  · exact exists_393 ho
  · exact exists_394 ho
  · exact exists_395 ho
  · exact exists_396 ho
  · exact exists_397 ho
  · exact exists_398 ho
  · exact exists_399 ho
  · exact exists_400 ho
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
  · exact exists_404 ho
  · exact exists_405 ho
  · exact exists_406 ho
  · exact exists_407 ho
  · exact exists_408 ho
  · exact exists_409 ho
  · exact exists_410 ho
  · exact exists_411 ho
  · exact exists_412 ho
  · exact exists_413 ho
  · exact exists_414 ho
  · exact exists_415 ho
  · exact exists_416 ho
  · exact exists_417 ho
  · exact exists_418 ho
  · exact exists_419 ho
  · exact exists_420 ho
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
  · exact exists_424 ho
  · exact exists_425 ho
  · exact exists_426 ho
  · exact exists_427 ho
  · exact exists_428 ho
  · exact exists_429 ho
  · exact exists_430 ho
  · exact exists_431 ho
  · exact exists_432 ho
  · exact exists_433 ho
  · exact exists_434 ho
  · exact exists_435 ho
  · exact exists_436 ho
  · exact exists_437 ho
  · exact exists_438 ho
  · exact exists_439 ho
  · exact exists_440 ho
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
  · exact exists_444 ho
  · exact exists_445 ho
  · exact exists_446 ho
  · exact exists_447 ho
  · exact exists_448 ho
  · exact exists_449 ho
  · exact exists_450 ho
  · exact exists_451 ho
  · exact exists_452 ho
  · exact exists_453 ho
  · exact exists_454 ho
  · exact exists_455 ho
  · exact exists_456 ho
  · exact exists_457 ho
  · exact exists_458 ho
  · exact exists_459 ho
  · exact exists_460 ho
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
  · exact exists_464 ho
  · exact exists_465 ho
  · exact exists_466 ho
  · exact exists_467 ho
  · exact exists_468 ho
  · exact exists_469 ho
  · exact exists_470 ho
  · exact exists_471 ho
  · exact exists_472 ho
  · exact exists_473 ho
  · exact exists_474 ho
  · exact exists_475 ho
  · exact exists_476 ho
  · exact exists_477 ho
  · exact exists_478 ho
  · exact exists_479 ho
  · exact exists_480 ho
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
  · exact exists_484 ho
  · exact exists_485 ho
  · exact exists_486 ho
  · exact exists_487 ho
  · exact exists_488 ho
  · exact exists_489 ho
  · exact exists_490 ho
  · exact exists_491 ho
  · exact exists_492 ho
  · exact exists_493 ho
  · exact exists_494 ho
  · exact exists_495 ho
  · exact exists_496 ho
  · exact exists_497 ho
  · exact exists_498 ho
  · exact exists_499 ho
  · exact exists_500 ho

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 500) (ho : Odd n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221) ho
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) ho
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) ho
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) ho
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301) ho
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321) ho
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) ho
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) ho
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) ho
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) ho
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) ho
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) ho
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) ho
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) ho
  exact exists_block_481_500 n h481 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → Odd n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 0 < n → Odd n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a262941_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0 ho
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h h0 ho
  · exact h1 n hn h ho

end OMA.R_oeis_a262941_R1_H2_R1_H2_R1
