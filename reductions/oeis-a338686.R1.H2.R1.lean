import OMAReductions.R_oeis_a338686_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is x^5 + y^2 + z^2 / 7 with y ≥ 1 and z ≥ 2.
  The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a338686_R1_H2_R1

private theorem exists_201 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 201 := by
  refine ⟨0, 4, 36, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 202 := by
  refine ⟨1, 4, 36, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 203 := by
  refine ⟨0, 11, 24, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 204 := by
  refine ⟨0, 3, 37, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 205 := by
  refine ⟨0, 13, 16, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 206 := by
  refine ⟨1, 13, 16, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 207 := by
  refine ⟨0, 1, 38, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 208 := by
  refine ⟨1, 1, 38, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 209 := by
  refine ⟨0, 9, 30, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 210 := by
  refine ⟨0, 2, 38, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 211 := by
  refine ⟨0, 4, 37, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 212 := by
  refine ⟨0, 10, 28, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 213 := by
  refine ⟨0, 12, 22, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 214 := by
  refine ⟨0, 7, 34, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 215 := by
  refine ⟨0, 3, 38, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 216 := by
  refine ⟨0, 14, 12, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 217 := by
  refine ⟨0, 11, 26, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 218 := by
  refine ⟨0, 1, 39, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 219 := by
  refine ⟨0, 8, 33, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 220 := by
  refine ⟨0, 5, 37, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 221 := by
  refine ⟨0, 2, 39, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 222 := by
  refine ⟨0, 4, 38, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 223 := by
  refine ⟨1, 4, 38, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 224 := by
  refine ⟨0, 7, 35, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 225 := by
  refine ⟨0, 11, 27, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 226 := by
  refine ⟨0, 3, 39, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 227 := by
  refine ⟨0, 9, 32, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 228 := by
  refine ⟨0, 10, 30, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 229 := by
  refine ⟨0, 1, 40, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 230 := by
  refine ⟨0, 15, 6, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 231 := by
  refine ⟨0, 5, 38, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 232 := by
  refine ⟨0, 2, 40, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 233 := by
  refine ⟨0, 4, 39, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 234 := by
  refine ⟨0, 7, 36, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 235 := by
  refine ⟨1, 7, 36, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 236 := by
  refine ⟨0, 9, 33, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 237 := by
  refine ⟨0, 3, 40, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 238 := by
  refine ⟨0, 13, 22, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 239 := by
  refine ⟨0, 8, 35, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 240 := by
  refine ⟨0, 12, 26, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 241 := by
  refine ⟨0, 1, 41, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 242 := by
  refine ⟨0, 5, 39, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 243 := by
  refine ⟨1, 5, 39, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 244 := by
  refine ⟨0, 2, 41, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 245 := by
  refine ⟨0, 15, 12, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 246 := by
  refine ⟨0, 9, 34, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 247 := by
  refine ⟨0, 14, 19, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 248 := by
  refine ⟨0, 12, 27, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 249 := by
  refine ⟨0, 3, 41, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 250 := by
  refine ⟨1, 3, 41, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 251 := by
  refine ⟨0, 13, 24, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 252 := by
  refine ⟨1, 13, 24, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 253 := by
  refine ⟨0, 1, 42, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 254 := by
  refine ⟨1, 1, 42, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 255 := by
  refine ⟨0, 7, 38, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 256 := by
  refine ⟨0, 2, 42, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 257 := by
  refine ⟨0, 15, 15, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 258 := by
  refine ⟨0, 11, 31, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 259 := by
  refine ⟨0, 8, 37, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 260 := by
  refine ⟨1, 8, 37, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 261 := by
  refine ⟨0, 3, 42, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 262 := by
  refine ⟨1, 3, 42, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 263 := by
  refine ⟨0, 16, 7, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 264 := by
  refine ⟨0, 6, 40, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 265 := by
  refine ⟨0, 1, 43, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 266 := by
  refine ⟨0, 7, 39, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 267 := by
  refine ⟨0, 11, 32, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 268 := by
  refine ⟨0, 2, 43, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 269 := by
  refine ⟨1, 2, 43, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 270 := by
  refine ⟨0, 8, 38, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 271 := by
  refine ⟨0, 14, 23, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 272 := by
  refine ⟨0, 12, 30, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 273 := by
  refine ⟨0, 3, 43, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 274 := by
  refine ⟨1, 3, 43, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 275 := by
  refine ⟨0, 10, 35, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 276 := by
  refine ⟨0, 6, 41, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 277 := by
  refine ⟨0, 1, 44, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 278 := by
  refine ⟨0, 14, 24, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 279 := by
  refine ⟨1, 14, 24, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 280 := by
  refine ⟨0, 2, 44, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 281 := by
  refine ⟨0, 8, 39, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 282 := by
  refine ⟨0, 15, 20, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 283 := by
  refine ⟨1, 15, 20, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 284 := by
  refine ⟨0, 16, 14, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 285 := by
  refine ⟨0, 3, 44, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 286 := by
  refine ⟨0, 11, 34, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 287 := by
  refine ⟨0, 9, 38, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 288 := by
  refine ⟨0, 6, 42, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 289 := by
  refine ⟨0, 5, 43, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 290 := by
  refine ⟨0, 1, 45, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 291 := by
  refine ⟨0, 17, 4, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 292 := by
  refine ⟨0, 4, 44, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 293 := by
  refine ⟨0, 2, 45, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 294 := by
  refine ⟨0, 15, 22, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 295 := by
  refine ⟨0, 10, 37, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 296 := by
  refine ⟨0, 11, 35, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 297 := by
  refine ⟨0, 13, 30, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 298 := by
  refine ⟨0, 3, 45, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 299 := by
  refine ⟨0, 12, 33, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 300 := by
  refine ⟨0, 6, 43, by decide, by decide, by decide⟩
private theorem exists_301 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 301 := by
  refine ⟨0, 5, 44, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 302 := by
  refine ⟨0, 16, 18, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 303 := by
  refine ⟨0, 1, 46, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 304 := by
  refine ⟨0, 8, 41, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 305 := by
  refine ⟨0, 4, 45, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 306 := by
  refine ⟨0, 2, 46, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 307 := by
  refine ⟨0, 15, 24, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 308 := by
  refine ⟨0, 14, 28, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 309 := by
  refine ⟨0, 9, 40, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 310 := by
  refine ⟨1, 9, 40, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 311 := by
  refine ⟨0, 3, 46, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 312 := by
  refine ⟨0, 6, 44, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 313 := by
  refine ⟨0, 7, 43, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 314 := by
  refine ⟨0, 5, 45, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 315 := by
  refine ⟨0, 13, 32, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 316 := by
  refine ⟨0, 1, 47, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 317 := by
  refine ⟨0, 10, 39, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 318 := by
  refine ⟨0, 4, 46, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 319 := by
  refine ⟨0, 2, 47, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 320 := by
  refine ⟨1, 2, 47, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 321 := by
  refine ⟨0, 9, 41, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 322 := by
  refine ⟨1, 9, 41, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 323 := by
  refine ⟨2, 17, 4, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 324 := by
  refine ⟨0, 3, 47, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 325 := by
  refine ⟨0, 6, 45, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 326 := by
  refine ⟨0, 18, 4, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 327 := by
  refine ⟨0, 5, 46, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 328 := by
  refine ⟨0, 8, 43, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 329 := by
  refine ⟨0, 12, 36, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 330 := by
  refine ⟨0, 1, 48, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 331 := by
  refine ⟨0, 4, 47, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 332 := by
  refine ⟨1, 4, 47, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 333 := by
  refine ⟨0, 2, 48, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 334 := by
  refine ⟨0, 13, 34, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 335 := by
  refine ⟨0, 17, 18, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 336 := by
  refine ⟨1, 17, 18, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 337 := by
  refine ⟨0, 15, 28, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 338 := by
  refine ⟨0, 3, 48, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 339 := by
  refine ⟨0, 12, 37, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 340 := by
  refine ⟨0, 5, 47, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 341 := by
  refine ⟨0, 18, 11, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 342 := by
  refine ⟨0, 14, 32, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 343 := by
  refine ⟨1, 14, 32, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 344 := by
  refine ⟨0, 1, 49, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 345 := by
  refine ⟨0, 4, 48, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 346 := by
  refine ⟨0, 17, 20, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 347 := by
  refine ⟨0, 2, 49, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 348 := by
  refine ⟨0, 18, 13, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 349 := by
  refine ⟨0, 11, 40, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = 350 := by
  refine ⟨0, 12, 38, by decide, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (hpos : 0 < n) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) hpos
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) hpos
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) hpos
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) hpos
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) hpos
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) hpos
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hpos
  exact exists_block_341_350 n hcut341 hhi hpos

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 0 < n →
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 0 < n →
    ∃ x y z : ℕ, 1 ≤ y ∧ 2 ≤ z ∧ x ^ 5 + y ^ 2 + z ^ 2 / 7 = n

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a338686_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a338686_R1_H2_R1

