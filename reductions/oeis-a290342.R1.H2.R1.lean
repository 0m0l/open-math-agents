import OMAReductions.R_oeis_a290342_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is x^2+2y^2 plus a positive triangular number.
  The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a290342_R1_H2_R1

private theorem exists_201 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 201 := by
  refine ⟨0, 10, 1, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 202 := by
  refine ⟨13, 4, 1, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 203 := by
  refine ⟨0, 10, 2, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 204 := by
  refine ⟨13, 4, 2, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 205 := by
  refine ⟨14, 2, 1, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 206 := by
  refine ⟨0, 10, 3, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 207 := by
  refine ⟨14, 2, 2, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 208 := by
  refine ⟨14, 1, 4, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 209 := by
  refine ⟨12, 5, 5, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 210 := by
  refine ⟨9, 8, 1, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 211 := by
  refine ⟨13, 4, 4, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 212 := by
  refine ⟨7, 9, 1, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 213 := by
  refine ⟨14, 1, 5, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 214 := by
  refine ⟨7, 9, 2, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 215 := by
  refine ⟨14, 3, 1, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 216 := by
  refine ⟨13, 4, 5, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 217 := by
  refine ⟨12, 6, 1, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 218 := by
  refine ⟨1, 9, 10, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 219 := by
  refine ⟨12, 6, 2, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 220 := by
  refine ⟨13, 5, 1, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 221 := by
  refine ⟨7, 9, 4, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 222 := by
  refine ⟨13, 5, 2, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 223 := by
  refine ⟨13, 3, 8, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 224 := by
  refine ⟨14, 3, 4, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 225 := by
  refine ⟨13, 5, 3, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 226 := by
  refine ⟨5, 10, 1, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 227 := by
  refine ⟨8, 9, 1, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 228 := by
  refine ⟨15, 1, 1, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 229 := by
  refine ⟨14, 4, 1, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 230 := by
  refine ⟨15, 1, 2, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 231 := by
  refine ⟨14, 4, 2, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 232 := by
  refine ⟨8, 9, 3, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 233 := by
  refine ⟨15, 1, 3, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 234 := by
  refine ⟨15, 2, 1, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 235 := by
  refine ⟨5, 10, 4, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 236 := by
  refine ⟨15, 2, 2, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 237 := by
  refine ⟨6, 10, 1, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 238 := by
  refine ⟨14, 4, 4, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 239 := by
  refine ⟨6, 10, 2, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 240 := by
  refine ⟨5, 10, 5, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 241 := by
  refine ⟨8, 9, 5, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 242 := by
  refine ⟨13, 6, 1, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 243 := by
  refine ⟨12, 7, 1, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 244 := by
  refine ⟨15, 3, 1, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 245 := by
  refine ⟨12, 7, 2, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 246 := by
  refine ⟨15, 3, 2, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 247 := by
  refine ⟨14, 5, 1, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 248 := by
  refine ⟨12, 7, 3, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 249 := by
  refine ⟨14, 5, 2, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 250 := by
  refine ⟨11, 8, 1, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 251 := by
  refine ⟨13, 6, 4, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 252 := by
  refine ⟨3, 11, 1, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 253 := by
  refine ⟨15, 3, 4, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 254 := by
  refine ⟨3, 11, 2, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 255 := by
  refine ⟨11, 8, 3, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 256 := by
  refine ⟨14, 5, 4, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 257 := by
  refine ⟨3, 11, 3, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 258 := by
  refine ⟨15, 4, 1, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 259 := by
  refine ⟨16, 1, 1, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 260 := by
  refine ⟨15, 4, 2, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 261 := by
  refine ⟨16, 1, 2, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 262 := by
  refine ⟨13, 6, 6, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 263 := by
  refine ⟨10, 9, 1, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 264 := by
  refine ⟨16, 1, 3, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 265 := by
  refine ⟨16, 2, 1, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 266 := by
  refine ⟨3, 11, 5, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 267 := by
  refine ⟨16, 2, 2, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 268 := by
  refine ⟨13, 7, 1, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 269 := by
  refine ⟨14, 6, 1, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 270 := by
  refine ⟨13, 7, 2, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 271 := by
  refine ⟨14, 6, 2, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 272 := by
  refine ⟨10, 9, 4, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 273 := by
  refine ⟨12, 8, 1, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 274 := by
  refine ⟨14, 6, 3, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 275 := by
  refine ⟨16, 3, 1, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 276 := by
  refine ⟨15, 5, 1, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 277 := by
  refine ⟨16, 3, 2, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 278 := by
  refine ⟨15, 5, 2, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 279 := by
  refine ⟨6, 11, 1, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 280 := by
  refine ⟨16, 3, 3, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 281 := by
  refine ⟨6, 11, 2, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 282 := by
  refine ⟨9, 10, 1, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 283 := by
  refine ⟨14, 6, 5, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 284 := by
  refine ⟨11, 9, 1, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 285 := by
  refine ⟨15, 5, 4, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 286 := by
  refine ⟨11, 9, 2, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 287 := by
  refine ⟨9, 10, 3, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 288 := by
  refine ⟨6, 11, 4, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 289 := by
  refine ⟨16, 4, 1, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 290 := by
  refine ⟨1, 12, 1, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 291 := by
  refine ⟨16, 4, 2, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 292 := by
  refine ⟨17, 1, 1, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 293 := by
  refine ⟨2, 12, 1, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 294 := by
  refine ⟨17, 1, 2, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 295 := by
  refine ⟨14, 7, 1, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 296 := by
  refine ⟨9, 10, 5, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 297 := by
  refine ⟨14, 7, 2, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 298 := by
  refine ⟨17, 2, 1, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 299 := by
  refine ⟨1, 12, 4, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 300 := by
  refine ⟨17, 2, 2, by decide, by decide, by decide⟩
private theorem exists_301 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 301 := by
  refine ⟨10, 10, 1, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 302 := by
  refine ⟨2, 12, 4, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 303 := by
  refine ⟨10, 10, 2, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 304 := by
  refine ⟨14, 7, 4, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 305 := by
  refine ⟨4, 12, 1, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 306 := by
  refine ⟨10, 10, 3, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 307 := by
  refine ⟨16, 5, 1, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 308 := by
  refine ⟨17, 3, 1, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 309 := by
  refine ⟨16, 5, 2, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 310 := by
  refine ⟨17, 3, 2, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 311 := by
  refine ⟨11, 9, 7, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 312 := by
  refine ⟨16, 5, 3, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 313 := by
  refine ⟨17, 3, 3, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 314 := by
  refine ⟨5, 12, 1, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 315 := by
  refine ⟨10, 10, 5, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 316 := by
  refine ⟨5, 12, 2, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 317 := by
  refine ⟨17, 3, 4, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 318 := by
  refine ⟨17, 2, 6, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 319 := by
  refine ⟨5, 12, 3, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 320 := by
  refine ⟨2, 12, 7, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 321 := by
  refine ⟨16, 5, 5, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 322 := by
  refine ⟨17, 4, 1, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 323 := by
  refine ⟨5, 12, 4, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 324 := by
  refine ⟨15, 7, 1, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 325 := by
  refine ⟨14, 8, 1, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 326 := by
  refine ⟨15, 7, 2, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 327 := by
  refine ⟨18, 1, 1, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 328 := by
  refine ⟨5, 12, 5, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 329 := by
  refine ⟨16, 6, 1, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 330 := by
  refine ⟨14, 8, 3, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 331 := by
  refine ⟨16, 6, 2, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 332 := by
  refine ⟨13, 9, 1, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 333 := by
  refine ⟨18, 2, 1, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 334 := by
  refine ⟨13, 9, 2, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 335 := by
  refine ⟨18, 2, 2, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 336 := by
  refine ⟨18, 1, 4, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 337 := by
  refine ⟨13, 9, 3, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 338 := by
  refine ⟨7, 12, 1, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 339 := by
  refine ⟨0, 13, 1, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 340 := by
  refine ⟨17, 5, 1, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 341 := by
  refine ⟨0, 13, 2, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 342 := by
  refine ⟨17, 5, 2, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 343 := by
  refine ⟨18, 3, 1, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 344 := by
  refine ⟨0, 13, 3, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 345 := by
  refine ⟨12, 10, 1, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 346 := by
  refine ⟨13, 9, 5, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 347 := by
  refine ⟨12, 10, 2, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 348 := by
  refine ⟨3, 13, 1, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 349 := by
  refine ⟨17, 5, 4, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = 350 := by
  refine ⟨3, 13, 2, by decide, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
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
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  interval_cases n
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
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  interval_cases n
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
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  interval_cases n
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
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h2 : 2 < n) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h2
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h2
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h2
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h2
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h2
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h2
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h2
  exact exists_block_341_350 n hcut341 hhi h2

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 2 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 2 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hn hN h2
  exact exists_of_range n hn hN h2

theorem main : H1 → H2 → OMA.R_oeis_a290342_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hn2
  · exact h1 n hn h hn2

end OMA.R_oeis_a290342_R1_H2_R1

