import OMAReductions.R_oeis_a262941_R1_H2_R1
import Mathlib

/-
  Every even n with 201 ≤ n ≤ 500 satisfies oeis-a262941.R1.H2.R1.H1.
  The leftover is every even n > 500.
-/

namespace OMA.R_oeis_a262941_R1_H2_R1_H1_R1

private theorem exists_201 (he : Even 201) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 201 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_202 (_ : Even 202) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 202 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 203 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_204 (_ : Even 204) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 204 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 205 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_206 (_ : Even 206) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 206 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 207 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_208 (_ : Even 208) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 208 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 209 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_210 (_ : Even 210) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 210 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_211 (he : Even 211) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 211 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_212 (_ : Even 212) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 212 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 213 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_214 (_ : Even 214) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 214 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 2, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 215 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_216 (_ : Even 216) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 216 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 217 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_218 (_ : Even 218) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 218 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 219 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_220 (_ : Even 220) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 220 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 8, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 221 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_222 (_ : Even 222) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 222 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 223 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_224 (_ : Even 224) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 224 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 225 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_226 (_ : Even 226) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 226 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 227 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_228 (_ : Even 228) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 228 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 229 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_230 (_ : Even 230) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 230 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 8, 6, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 231 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_232 (_ : Even 232) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 232 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 233 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_234 (_ : Even 234) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 234 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 235 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_236 (_ : Even 236) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 236 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 8, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 237 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_238 (_ : Even 238) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 238 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 4, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 239 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_240 (_ : Even 240) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 240 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 241 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_242 (_ : Even 242) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 242 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 243 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_244 (_ : Even 244) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 244 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 6, 18, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 245 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_246 (_ : Even 246) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 246 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 9, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 247 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_248 (_ : Even 248) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 248 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 249 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_250 (_ : Even 250) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 250 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 251 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_252 (_ : Even 252) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 252 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 253 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_254 (_ : Even 254) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 254 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 255 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_256 (_ : Even 256) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 256 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 257 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_258 (_ : Even 258) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 258 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 11, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 259 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_260 (_ : Even 260) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 260 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 261 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_262 (_ : Even 262) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 262 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 263 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_264 (_ : Even 264) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 264 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 265 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_266 (_ : Even 266) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 266 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 267 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_268 (_ : Even 268) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 268 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 9, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 269 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_270 (_ : Even 270) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 270 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 271 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_272 (_ : Even 272) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 272 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 273 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_274 (_ : Even 274) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 274 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 2, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 275 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_276 (_ : Even 276) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 276 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 277 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_278 (_ : Even 278) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 278 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 279 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_280 (_ : Even 280) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 280 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 8, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 281 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_282 (_ : Even 282) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 282 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 283 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_284 (_ : Even 284) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 284 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 285 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_286 (_ : Even 286) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 286 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 287 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_288 (_ : Even 288) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 288 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 289 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_290 (_ : Even 290) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 290 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 291 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_292 (_ : Even 292) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 292 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 293 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_294 (_ : Even 294) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 294 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 295 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_296 (_ : Even 296) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 296 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 10, 5, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 297 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_298 (_ : Even 298) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 298 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 299 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_300 (_ : Even 300) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 300 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 301 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_302 (_ : Even 302) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 302 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 303 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_304 (_ : Even 304) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 304 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 5, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 305 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_306 (_ : Even 306) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 306 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 10, 14, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 307 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_308 (_ : Even 308) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 308 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 309 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_310 (_ : Even 310) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 310 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 6, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 311 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_312 (_ : Even 312) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 312 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 0, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 313 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_314 (_ : Even 314) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 314 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 9, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 315 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_316 (_ : Even 316) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 316 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 317 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_318 (_ : Even 318) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 318 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 319 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_320 (_ : Even 320) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 320 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 321 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_322 (_ : Even 322) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 322 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 323 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_324 (_ : Even 324) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 324 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 8, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 325 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_326 (_ : Even 326) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 326 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 327 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_328 (_ : Even 328) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 328 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 329 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_330 (_ : Even 330) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 330 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 7, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 331 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_332 (_ : Even 332) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 332 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 333 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_334 (_ : Even 334) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 334 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 2, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 335 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_336 (_ : Even 336) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 336 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 337 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_338 (_ : Even 338) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 338 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 339 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_340 (_ : Even 340) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 340 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 341 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_342 (_ : Even 342) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 342 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 2, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 343 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_344 (_ : Even 344) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 344 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 3, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 345 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_346 (_ : Even 346) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 346 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨2, 1, 9, 6, Or.inr rfl, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 347 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_348 (_ : Even 348) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 348 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 349 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_350 (_ : Even 350) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 350 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 351 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_352 (_ : Even 352) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 352 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 353 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_354 (_ : Even 354) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 354 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 11, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 355 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_356 (_ : Even 356) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 356 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 6, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 357 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_358 (_ : Even 358) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 358 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 359 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_360 (_ : Even 360) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 360 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 2, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_361 (he : Even 361) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 361 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_362 (_ : Even 362) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 362 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 363 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_364 (_ : Even 364) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 364 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 6, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_365 (he : Even 365) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 365 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_366 (_ : Even 366) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 366 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 12, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_367 (he : Even 367) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 367 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_368 (_ : Even 368) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 368 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 9, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_369 (he : Even 369) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 369 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_370 (_ : Even 370) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 370 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_371 (he : Even 371) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 371 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_372 (_ : Even 372) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 372 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_373 (he : Even 373) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 373 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_374 (_ : Even 374) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 374 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_375 (he : Even 375) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 375 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_376 (_ : Even 376) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 376 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 5, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_377 (he : Even 377) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 377 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_378 (_ : Even 378) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 378 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_379 (he : Even 379) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 379 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_380 (_ : Even 380) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 380 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_381 (he : Even 381) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 381 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_382 (_ : Even 382) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 382 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 8, 22, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_383 (he : Even 383) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 383 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_384 (_ : Even 384) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 384 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 4, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_385 (he : Even 385) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 385 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_386 (_ : Even 386) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 386 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_387 (he : Even 387) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 387 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_388 (_ : Even 388) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 388 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 6, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_389 (he : Even 389) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 389 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_390 (_ : Even 390) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 390 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_391 (he : Even 391) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 391 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_392 (_ : Even 392) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 392 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_393 (he : Even 393) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 393 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_394 (_ : Even 394) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 394 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 9, 21, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_395 (he : Even 395) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 395 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_396 (_ : Even 396) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 396 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_397 (he : Even 397) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 397 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_398 (_ : Even 398) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 398 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_399 (he : Even 399) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 399 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_400 (_ : Even 400) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 400 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 2, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_401 (he : Even 401) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 401 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_402 (_ : Even 402) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 402 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_403 (he : Even 403) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 403 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_404 (_ : Even 404) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 404 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 8, 23, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_405 (he : Even 405) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 405 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_406 (_ : Even 406) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 406 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_407 (he : Even 407) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 407 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_408 (_ : Even 408) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 408 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_409 (he : Even 409) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 409 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_410 (_ : Even 410) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 410 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_411 (he : Even 411) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 411 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_412 (_ : Even 412) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 412 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_413 (he : Even 413) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 413 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_414 (_ : Even 414) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 414 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 2, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_415 (he : Even 415) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 415 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_416 (_ : Even 416) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 416 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_417 (he : Even 417) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 417 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_418 (_ : Even 418) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 418 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 14, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_419 (he : Even 419) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 419 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_420 (_ : Even 420) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 420 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 7, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_421 (he : Even 421) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 421 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_422 (_ : Even 422) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 422 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 0, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_423 (he : Even 423) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 423 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_424 (_ : Even 424) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 424 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 3, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_425 (he : Even 425) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 425 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_426 (_ : Even 426) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 426 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 4, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_427 (he : Even 427) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 427 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_428 (_ : Even 428) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 428 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_429 (he : Even 429) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 429 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_430 (_ : Even 430) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 430 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 13, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_431 (he : Even 431) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 431 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_432 (_ : Even 432) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 432 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_433 (he : Even 433) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 433 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_434 (_ : Even 434) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 434 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 1, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_435 (he : Even 435) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 435 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_436 (_ : Even 436) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 436 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_437 (he : Even 437) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 437 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_438 (_ : Even 438) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 438 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 4, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_439 (he : Even 439) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 439 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_440 (_ : Even 440) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 440 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 3, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_441 (he : Even 441) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 441 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_442 (_ : Even 442) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 442 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 12, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_443 (he : Even 443) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 443 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_444 (_ : Even 444) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 444 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 2, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_445 (he : Even 445) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 445 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_446 (_ : Even 446) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 446 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 4, 0, 19, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_447 (he : Even 447) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 447 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_448 (_ : Even 448) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 448 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 14, 10, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_449 (he : Even 449) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 449 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_450 (_ : Even 450) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 450 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_451 (he : Even 451) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 451 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_452 (_ : Even 452) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 452 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 11, 20, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_453 (he : Even 453) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 453 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_454 (_ : Even 454) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 454 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 29, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_455 (he : Even 455) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 455 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_456 (_ : Even 456) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 456 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 5, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_457 (he : Even 457) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 457 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_458 (_ : Even 458) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 458 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 15, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_459 (he : Even 459) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 459 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_460 (_ : Even 460) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 460 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 4, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_461 (he : Even 461) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 461 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_462 (_ : Even 462) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 462 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 9, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_463 (he : Even 463) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 463 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_464 (_ : Even 464) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 464 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 4, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_465 (he : Even 465) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 465 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_466 (_ : Even 466) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 466 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 0, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_467 (he : Even 467) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 467 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_468 (_ : Even 468) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 468 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 1, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 469 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_470 (_ : Even 470) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 470 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 14, 12, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 471 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_472 (_ : Even 472) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 472 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 15, 6, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 473 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_474 (_ : Even 474) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 474 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 13, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_475 (he : Even 475) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 475 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_476 (_ : Even 476) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 476 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 7, 27, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 477 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_478 (_ : Even 478) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 478 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 6, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 479 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_480 (_ : Even 480) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 480 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 8, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 481 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_482 (_ : Even 482) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 482 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 3, 5, 26, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 483 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_484 (_ : Even 484) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 484 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 3, 30, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_485 (he : Even 485) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 485 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_486 (_ : Even 486) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 486 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 15, 8, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_487 (he : Even 487) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 487 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_488 (_ : Even 488) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 488 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 9, 25, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 489 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_490 (_ : Even 490) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 490 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 13, 16, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 491 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_492 (_ : Even 492) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 492 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 1, 13, 17, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_493 (he : Even 493) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 493 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_494 (_ : Even 494) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 494 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 2, 6, 28, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 495 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_496 (_ : Even 496) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 496 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 0, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_497 (he : Even 497) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 497 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_498 (_ : Even 498) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 498 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 1, 31, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 499 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  absurd he (by decide)
private theorem exists_500 (_ : Even 500) : ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ 500 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 :=
  ⟨1, 0, 10, 24, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_201 he
  · exact exists_202 he
  · exact exists_203 he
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
  · exact exists_214 he
  · exact exists_215 he
  · exact exists_216 he
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he
  · exact exists_351 he
  · exact exists_352 he
  · exact exists_353 he
  · exact exists_354 he
  · exact exists_355 he
  · exact exists_356 he
  · exact exists_357 he
  · exact exists_358 he
  · exact exists_359 he
  · exact exists_360 he
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_361 he
  · exact exists_362 he
  · exact exists_363 he
  · exact exists_364 he
  · exact exists_365 he
  · exact exists_366 he
  · exact exists_367 he
  · exact exists_368 he
  · exact exists_369 he
  · exact exists_370 he
  · exact exists_371 he
  · exact exists_372 he
  · exact exists_373 he
  · exact exists_374 he
  · exact exists_375 he
  · exact exists_376 he
  · exact exists_377 he
  · exact exists_378 he
  · exact exists_379 he
  · exact exists_380 he
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_381 he
  · exact exists_382 he
  · exact exists_383 he
  · exact exists_384 he
  · exact exists_385 he
  · exact exists_386 he
  · exact exists_387 he
  · exact exists_388 he
  · exact exists_389 he
  · exact exists_390 he
  · exact exists_391 he
  · exact exists_392 he
  · exact exists_393 he
  · exact exists_394 he
  · exact exists_395 he
  · exact exists_396 he
  · exact exists_397 he
  · exact exists_398 he
  · exact exists_399 he
  · exact exists_400 he
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_401 he
  · exact exists_402 he
  · exact exists_403 he
  · exact exists_404 he
  · exact exists_405 he
  · exact exists_406 he
  · exact exists_407 he
  · exact exists_408 he
  · exact exists_409 he
  · exact exists_410 he
  · exact exists_411 he
  · exact exists_412 he
  · exact exists_413 he
  · exact exists_414 he
  · exact exists_415 he
  · exact exists_416 he
  · exact exists_417 he
  · exact exists_418 he
  · exact exists_419 he
  · exact exists_420 he
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_421 he
  · exact exists_422 he
  · exact exists_423 he
  · exact exists_424 he
  · exact exists_425 he
  · exact exists_426 he
  · exact exists_427 he
  · exact exists_428 he
  · exact exists_429 he
  · exact exists_430 he
  · exact exists_431 he
  · exact exists_432 he
  · exact exists_433 he
  · exact exists_434 he
  · exact exists_435 he
  · exact exists_436 he
  · exact exists_437 he
  · exact exists_438 he
  · exact exists_439 he
  · exact exists_440 he
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_441 he
  · exact exists_442 he
  · exact exists_443 he
  · exact exists_444 he
  · exact exists_445 he
  · exact exists_446 he
  · exact exists_447 he
  · exact exists_448 he
  · exact exists_449 he
  · exact exists_450 he
  · exact exists_451 he
  · exact exists_452 he
  · exact exists_453 he
  · exact exists_454 he
  · exact exists_455 he
  · exact exists_456 he
  · exact exists_457 he
  · exact exists_458 he
  · exact exists_459 he
  · exact exists_460 he
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_461 he
  · exact exists_462 he
  · exact exists_463 he
  · exact exists_464 he
  · exact exists_465 he
  · exact exists_466 he
  · exact exists_467 he
  · exact exists_468 he
  · exact exists_469 he
  · exact exists_470 he
  · exact exists_471 he
  · exact exists_472 he
  · exact exists_473 he
  · exact exists_474 he
  · exact exists_475 he
  · exact exists_476 he
  · exact exists_477 he
  · exact exists_478 he
  · exact exists_479 he
  · exact exists_480 he
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  interval_cases n
  · exact exists_481 he
  · exact exists_482 he
  · exact exists_483 he
  · exact exists_484 he
  · exact exists_485 he
  · exact exists_486 he
  · exact exists_487 he
  · exact exists_488 he
  · exact exists_489 he
  · exact exists_490 he
  · exact exists_491 he
  · exact exists_492 he
  · exact exists_493 he
  · exact exists_494 he
  · exact exists_495 he
  · exact exists_496 he
  · exact exists_497 he
  · exact exists_498 he
  · exact exists_499 he
  · exact exists_500 he

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 500) (he : Even n) :
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221) he
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241) he
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261) he
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281) he
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301) he
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321) he
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) he
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) he
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) he
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) he
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) he
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) he
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) he
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) he
  exact exists_block_481_500 n h481 hN he

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → Even n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 0 < n → Even n → ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧ n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a262941_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 he
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h h0 he
  · exact h1 n hn h he

end OMA.R_oeis_a262941_R1_H2_R1_H1_R1
