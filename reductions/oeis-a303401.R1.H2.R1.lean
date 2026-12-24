import OMAReductions.R_oeis_a303401_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 and 1 < n is a sum of two pentagonal numbers and two
  powers of three. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a303401_R1_H2_R1

open OMA.S_oeis_a303401

private theorem exists_201 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 201 := by
  refine ⟨0, 9, 1, 4, by decide⟩
private theorem exists_202 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 202 := by
  refine ⟨1, 9, 1, 4, by decide⟩
private theorem exists_203 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 203 := by
  refine ⟨4, 10, 2, 3, by decide⟩
private theorem exists_204 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 204 := by
  refine ⟨0, 11, 0, 3, by decide⟩
private theorem exists_205 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 205 := by
  refine ⟨1, 11, 0, 3, by decide⟩
private theorem exists_206 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 206 := by
  refine ⟨0, 11, 1, 3, by decide⟩
private theorem exists_207 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 207 := by
  refine ⟨0, 9, 2, 4, by decide⟩
private theorem exists_208 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 208 := by
  refine ⟨1, 9, 2, 4, by decide⟩
private theorem exists_209 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 209 := by
  refine ⟨2, 11, 0, 3, by decide⟩
private theorem exists_210 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 210 := by
  refine ⟨4, 11, 1, 2, by decide⟩
private theorem exists_211 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 211 := by
  refine ⟨2, 11, 1, 3, by decide⟩
private theorem exists_212 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 212 := by
  refine ⟨0, 11, 2, 3, by decide⟩
private theorem exists_213 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 213 := by
  refine ⟨0, 6, 4, 4, by decide⟩
private theorem exists_214 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 214 := by
  refine ⟨0, 12, 0, 1, by decide⟩
private theorem exists_215 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 215 := by
  refine ⟨1, 12, 0, 1, by decide⟩
private theorem exists_216 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 216 := by
  refine ⟨0, 12, 1, 1, by decide⟩
private theorem exists_217 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 217 := by
  refine ⟨1, 12, 1, 1, by decide⟩
private theorem exists_218 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 218 := by
  refine ⟨2, 6, 4, 4, by decide⟩
private theorem exists_219 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 219 := by
  refine ⟨2, 12, 0, 1, by decide⟩
private theorem exists_220 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 220 := by
  refine ⟨0, 12, 0, 2, by decide⟩
private theorem exists_221 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 221 := by
  refine ⟨1, 12, 0, 2, by decide⟩
private theorem exists_222 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 222 := by
  refine ⟨0, 12, 1, 2, by decide⟩
private theorem exists_223 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 223 := by
  refine ⟨1, 12, 1, 2, by decide⟩
private theorem exists_224 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 224 := by
  refine ⟨3, 11, 2, 3, by decide⟩
private theorem exists_225 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 225 := by
  refine ⟨0, 9, 3, 4, by decide⟩
private theorem exists_226 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 226 := by
  refine ⟨1, 9, 3, 4, by decide⟩
private theorem exists_227 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 227 := by
  refine ⟨0, 10, 0, 4, by decide⟩
private theorem exists_228 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 228 := by
  refine ⟨0, 12, 2, 2, by decide⟩
private theorem exists_229 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 229 := by
  refine ⟨0, 10, 1, 4, by decide⟩
private theorem exists_230 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 230 := by
  refine ⟨0, 11, 3, 3, by decide⟩
private theorem exists_231 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 231 := by
  refine ⟨1, 11, 3, 3, by decide⟩
private theorem exists_232 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 232 := by
  refine ⟨0, 7, 4, 4, by decide⟩
private theorem exists_233 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 233 := by
  refine ⟨1, 7, 4, 4, by decide⟩
private theorem exists_234 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 234 := by
  refine ⟨2, 10, 1, 4, by decide⟩
private theorem exists_235 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 235 := by
  refine ⟨0, 10, 2, 4, by decide⟩
private theorem exists_236 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 236 := by
  refine ⟨1, 10, 2, 4, by decide⟩
private theorem exists_237 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 237 := by
  refine ⟨2, 7, 4, 4, by decide⟩
private theorem exists_238 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 238 := by
  refine ⟨0, 12, 0, 3, by decide⟩
private theorem exists_239 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 239 := by
  refine ⟨1, 12, 0, 3, by decide⟩
private theorem exists_240 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 240 := by
  refine ⟨0, 12, 1, 3, by decide⟩
private theorem exists_241 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 241 := by
  refine ⟨1, 12, 1, 3, by decide⟩
private theorem exists_242 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 242 := by
  refine ⟨3, 11, 3, 3, by decide⟩
private theorem exists_243 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 243 := by
  refine ⟨2, 12, 0, 3, by decide⟩
private theorem exists_244 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 244 := by
  refine ⟨0, 0, 0, 5, by decide⟩
private theorem exists_245 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 245 := by
  refine ⟨0, 1, 0, 5, by decide⟩
private theorem exists_246 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 246 := by
  refine ⟨0, 0, 1, 5, by decide⟩
private theorem exists_247 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 247 := by
  refine ⟨0, 1, 1, 5, by decide⟩
private theorem exists_248 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 248 := by
  refine ⟨1, 1, 1, 5, by decide⟩
private theorem exists_249 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 249 := by
  refine ⟨0, 2, 0, 5, by decide⟩
private theorem exists_250 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 250 := by
  refine ⟨1, 2, 0, 5, by decide⟩
private theorem exists_251 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 251 := by
  refine ⟨0, 2, 1, 5, by decide⟩
private theorem exists_252 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 252 := by
  refine ⟨0, 0, 2, 5, by decide⟩
private theorem exists_253 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 253 := by
  refine ⟨0, 1, 2, 5, by decide⟩
private theorem exists_254 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 254 := by
  refine ⟨0, 8, 4, 4, by decide⟩
private theorem exists_255 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 255 := by
  refine ⟨1, 8, 4, 4, by decide⟩
private theorem exists_256 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 256 := by
  refine ⟨0, 3, 0, 5, by decide⟩
private theorem exists_257 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 257 := by
  refine ⟨0, 2, 2, 5, by decide⟩
private theorem exists_258 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 258 := by
  refine ⟨0, 3, 1, 5, by decide⟩
private theorem exists_259 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 259 := by
  refine ⟨0, 13, 1, 2, by decide⟩
private theorem exists_260 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 260 := by
  refine ⟨0, 11, 1, 4, by decide⟩
private theorem exists_261 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 261 := by
  refine ⟨1, 11, 1, 4, by decide⟩
private theorem exists_262 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 262 := by
  refine ⟨2, 2, 2, 5, by decide⟩
private theorem exists_263 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 263 := by
  refine ⟨2, 3, 1, 5, by decide⟩
private theorem exists_264 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 264 := by
  refine ⟨0, 3, 2, 5, by decide⟩
private theorem exists_265 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 265 := by
  refine ⟨0, 13, 2, 2, by decide⟩
private theorem exists_266 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 266 := by
  refine ⟨0, 4, 0, 5, by decide⟩
private theorem exists_267 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 267 := by
  refine ⟨1, 4, 0, 5, by decide⟩
private theorem exists_268 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 268 := by
  refine ⟨0, 4, 1, 5, by decide⟩
private theorem exists_269 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 269 := by
  refine ⟨1, 4, 1, 5, by decide⟩
private theorem exists_270 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 270 := by
  refine ⟨0, 0, 3, 5, by decide⟩
private theorem exists_271 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 271 := by
  refine ⟨0, 1, 3, 5, by decide⟩
private theorem exists_272 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 272 := by
  refine ⟨1, 1, 3, 5, by decide⟩
private theorem exists_273 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 273 := by
  refine ⟨2, 4, 1, 5, by decide⟩
private theorem exists_274 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 274 := by
  refine ⟨0, 4, 2, 5, by decide⟩
private theorem exists_275 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 275 := by
  refine ⟨0, 2, 3, 5, by decide⟩
private theorem exists_276 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 276 := by
  refine ⟨1, 2, 3, 5, by decide⟩
private theorem exists_277 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 277 := by
  refine ⟨0, 13, 1, 3, by decide⟩
private theorem exists_278 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 278 := by
  refine ⟨1, 13, 1, 3, by decide⟩
private theorem exists_279 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 279 := by
  refine ⟨0, 5, 0, 5, by decide⟩
private theorem exists_280 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 280 := by
  refine ⟨1, 5, 0, 5, by decide⟩
private theorem exists_281 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 281 := by
  refine ⟨0, 5, 1, 5, by decide⟩
private theorem exists_282 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 282 := by
  refine ⟨0, 3, 3, 5, by decide⟩
private theorem exists_283 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 283 := by
  refine ⟨0, 13, 2, 3, by decide⟩
private theorem exists_284 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 284 := by
  refine ⟨0, 11, 3, 4, by decide⟩
private theorem exists_285 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 285 := by
  refine ⟨1, 11, 3, 4, by decide⟩
private theorem exists_286 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 286 := by
  refine ⟨2, 5, 1, 5, by decide⟩
private theorem exists_287 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 287 := by
  refine ⟨0, 5, 2, 5, by decide⟩
private theorem exists_288 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 288 := by
  refine ⟨1, 5, 2, 5, by decide⟩
private theorem exists_289 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 289 := by
  refine ⟨0, 14, 0, 0, by decide⟩
private theorem exists_290 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 290 := by
  refine ⟨1, 14, 0, 0, by decide⟩
private theorem exists_291 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 291 := by
  refine ⟨0, 14, 0, 1, by decide⟩
private theorem exists_292 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 292 := by
  refine ⟨0, 4, 3, 5, by decide⟩
private theorem exists_293 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 293 := by
  refine ⟨0, 14, 1, 1, by decide⟩
private theorem exists_294 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 294 := by
  refine ⟨0, 12, 1, 4, by decide⟩
private theorem exists_295 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 295 := by
  refine ⟨0, 6, 0, 5, by decide⟩
private theorem exists_296 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 296 := by
  refine ⟨1, 6, 0, 5, by decide⟩
private theorem exists_297 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 297 := by
  refine ⟨0, 6, 1, 5, by decide⟩
private theorem exists_298 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 298 := by
  refine ⟨1, 6, 1, 5, by decide⟩
private theorem exists_299 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 299 := by
  refine ⟨0, 14, 1, 2, by decide⟩
private theorem exists_300 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 300 := by
  refine ⟨0, 12, 2, 4, by decide⟩
private theorem exists_301 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 301 := by
  refine ⟨0, 13, 3, 3, by decide⟩
private theorem exists_302 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 302 := by
  refine ⟨1, 13, 3, 3, by decide⟩
private theorem exists_303 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 303 := by
  refine ⟨0, 6, 2, 5, by decide⟩
private theorem exists_304 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 304 := by
  refine ⟨1, 6, 2, 5, by decide⟩
private theorem exists_305 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 305 := by
  refine ⟨0, 5, 3, 5, by decide⟩
private theorem exists_306 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 306 := by
  refine ⟨1, 5, 3, 5, by decide⟩
private theorem exists_307 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 307 := by
  refine ⟨0, 10, 4, 4, by decide⟩
private theorem exists_308 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 308 := by
  refine ⟨1, 10, 4, 4, by decide⟩
private theorem exists_309 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 309 := by
  refine ⟨3, 6, 1, 5, by decide⟩
private theorem exists_310 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 310 := by
  refine ⟨2, 5, 3, 5, by decide⟩
private theorem exists_311 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 311 := by
  refine ⟨3, 14, 1, 2, by decide⟩
private theorem exists_312 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 312 := by
  refine ⟨2, 10, 4, 4, by decide⟩
private theorem exists_313 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 313 := by
  refine ⟨3, 13, 3, 3, by decide⟩
private theorem exists_314 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 314 := by
  refine ⟨0, 7, 0, 5, by decide⟩
private theorem exists_315 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 315 := by
  refine ⟨0, 14, 0, 3, by decide⟩
private theorem exists_316 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 316 := by
  refine ⟨0, 7, 1, 5, by decide⟩
private theorem exists_317 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 317 := by
  refine ⟨0, 14, 1, 3, by decide⟩
private theorem exists_318 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 318 := by
  refine ⟨0, 12, 3, 4, by decide⟩
private theorem exists_319 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 319 := by
  refine ⟨1, 12, 3, 4, by decide⟩
private theorem exists_320 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 320 := by
  refine ⟨2, 14, 0, 3, by decide⟩
private theorem exists_321 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 321 := by
  refine ⟨0, 6, 3, 5, by decide⟩
private theorem exists_322 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 322 := by
  refine ⟨0, 7, 2, 5, by decide⟩
private theorem exists_323 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 323 := by
  refine ⟨0, 14, 2, 3, by decide⟩
private theorem exists_324 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 324 := by
  refine ⟨0, 0, 4, 5, by decide⟩
private theorem exists_325 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 325 := by
  refine ⟨0, 1, 4, 5, by decide⟩
private theorem exists_326 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 326 := by
  refine ⟨1, 1, 4, 5, by decide⟩
private theorem exists_327 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 327 := by
  refine ⟨2, 7, 2, 5, by decide⟩
private theorem exists_328 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 328 := by
  refine ⟨2, 14, 2, 3, by decide⟩
private theorem exists_329 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 329 := by
  refine ⟨0, 2, 4, 5, by decide⟩
private theorem exists_330 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 330 := by
  refine ⟨1, 2, 4, 5, by decide⟩
private theorem exists_331 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 331 := by
  refine ⟨0, 13, 1, 4, by decide⟩
private theorem exists_332 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 332 := by
  refine ⟨0, 15, 0, 0, by decide⟩
private theorem exists_333 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 333 := by
  refine ⟨1, 15, 0, 0, by decide⟩
private theorem exists_334 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 334 := by
  refine ⟨0, 15, 0, 1, by decide⟩
private theorem exists_335 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 335 := by
  refine ⟨1, 15, 0, 1, by decide⟩
private theorem exists_336 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 336 := by
  refine ⟨0, 3, 4, 5, by decide⟩
private theorem exists_337 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 337 := by
  refine ⟨0, 13, 2, 4, by decide⟩
private theorem exists_338 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 338 := by
  refine ⟨0, 8, 1, 5, by decide⟩
private theorem exists_339 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 339 := by
  refine ⟨1, 8, 1, 5, by decide⟩
private theorem exists_340 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 340 := by
  refine ⟨0, 7, 3, 5, by decide⟩
private theorem exists_341 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 341 := by
  refine ⟨0, 14, 3, 3, by decide⟩
private theorem exists_342 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 342 := by
  refine ⟨0, 15, 1, 2, by decide⟩
private theorem exists_343 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 343 := by
  refine ⟨1, 15, 1, 2, by decide⟩
private theorem exists_344 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 344 := by
  refine ⟨0, 8, 2, 5, by decide⟩
private theorem exists_345 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 345 := by
  refine ⟨1, 8, 2, 5, by decide⟩
private theorem exists_346 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 346 := by
  refine ⟨0, 4, 4, 5, by decide⟩
private theorem exists_347 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 347 := by
  refine ⟨1, 4, 4, 5, by decide⟩
private theorem exists_348 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 348 := by
  refine ⟨0, 15, 2, 2, by decide⟩
private theorem exists_349 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 349 := by
  refine ⟨1, 15, 2, 2, by decide⟩
private theorem exists_350 :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = 350 := by
  refine ⟨3, 8, 1, 5, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (hn1 : 1 < n) :
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) hn1
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) hn1
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) hn1
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) hn1
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) hn1
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) hn1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hn1
  exact exists_block_341_350 n hcut341 hhi hn1

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n

theorem H1_holds : H1 := by
  intro n hn hN hn1
  exact exists_of_range n hn hN hn1

theorem main : H1 → H2 → OMA.R_oeis_a303401_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a303401_R1_H2_R1

