import OMAReductions.R_oeis_a303235_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is a sum of two powers of two and two triangular
  numbers. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a303235_R1_H2_R1

private theorem exists_201 :
    ∃ x y a b : ℕ, x ≤ y ∧ 201 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 7, 18, by decide, by decide⟩
private theorem exists_202 :
    ∃ x y a b : ℕ, x ≤ y ∧ 202 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 19, by decide, by decide⟩
private theorem exists_203 :
    ∃ x y a b : ℕ, x ≤ y ∧ 203 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 19, by decide, by decide⟩
private theorem exists_204 :
    ∃ x y a b : ℕ, x ≤ y ∧ 204 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 11, 16, by decide, by decide⟩
private theorem exists_205 :
    ∃ x y a b : ℕ, x ≤ y ∧ 205 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 11, 16, by decide, by decide⟩
private theorem exists_206 :
    ∃ x y a b : ℕ, x ≤ y ∧ 206 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 11, 16, by decide, by decide⟩
private theorem exists_207 :
    ∃ x y a b : ℕ, x ≤ y ∧ 207 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 19, by decide, by decide⟩
private theorem exists_208 :
    ∃ x y a b : ℕ, x ≤ y ∧ 208 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 19, by decide, by decide⟩
private theorem exists_209 :
    ∃ x y a b : ℕ, x ≤ y ∧ 209 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 18, by decide, by decide⟩
private theorem exists_210 :
    ∃ x y a b : ℕ, x ≤ y ∧ 210 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 10, 17, by decide, by decide⟩
private theorem exists_211 :
    ∃ x y a b : ℕ, x ≤ y ∧ 211 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 10, 17, by decide, by decide⟩
private theorem exists_212 :
    ∃ x y a b : ℕ, x ≤ y ∧ 212 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 20, by decide, by decide⟩
private theorem exists_213 :
    ∃ x y a b : ℕ, x ≤ y ∧ 213 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 20, by decide, by decide⟩
private theorem exists_214 :
    ∃ x y a b : ℕ, x ≤ y ∧ 214 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 1, 20, by decide, by decide⟩
private theorem exists_215 :
    ∃ x y a b : ℕ, x ≤ y ∧ 215 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 20, by decide, by decide⟩
private theorem exists_216 :
    ∃ x y a b : ℕ, x ≤ y ∧ 216 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 12, 16, by decide, by decide⟩
private theorem exists_217 :
    ∃ x y a b : ℕ, x ≤ y ∧ 217 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 12, 16, by decide, by decide⟩
private theorem exists_218 :
    ∃ x y a b : ℕ, x ≤ y ∧ 218 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 20, by decide, by decide⟩
private theorem exists_219 :
    ∃ x y a b : ℕ, x ≤ y ∧ 219 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 3, 20, by decide, by decide⟩
private theorem exists_220 :
    ∃ x y a b : ℕ, x ≤ y ∧ 220 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 7, 19, by decide, by decide⟩
private theorem exists_221 :
    ∃ x y a b : ℕ, x ≤ y ∧ 221 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 11, 17, by decide, by decide⟩
private theorem exists_222 :
    ∃ x y a b : ℕ, x ≤ y ∧ 222 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 20, by decide, by decide⟩
private theorem exists_223 :
    ∃ x y a b : ℕ, x ≤ y ∧ 223 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 20, by decide, by decide⟩
private theorem exists_224 :
    ∃ x y a b : ℕ, x ≤ y ∧ 224 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 4, 20, by decide, by decide⟩
private theorem exists_225 :
    ∃ x y a b : ℕ, x ≤ y ∧ 225 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 4, 20, by decide, by decide⟩
private theorem exists_226 :
    ∃ x y a b : ℕ, x ≤ y ∧ 226 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 2, 4, 20, by decide, by decide⟩
private theorem exists_227 :
    ∃ x y a b : ℕ, x ≤ y ∧ 227 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 20, by decide, by decide⟩
private theorem exists_228 :
    ∃ x y a b : ℕ, x ≤ y ∧ 228 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 19, by decide, by decide⟩
private theorem exists_229 :
    ∃ x y a b : ℕ, x ≤ y ∧ 229 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 13, 16, by decide, by decide⟩
private theorem exists_230 :
    ∃ x y a b : ℕ, x ≤ y ∧ 230 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 13, 16, by decide, by decide⟩
private theorem exists_231 :
    ∃ x y a b : ℕ, x ≤ y ∧ 231 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 13, 16, by decide, by decide⟩
private theorem exists_232 :
    ∃ x y a b : ℕ, x ≤ y ∧ 232 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 13, 16, by decide, by decide⟩
private theorem exists_233 :
    ∃ x y a b : ℕ, x ≤ y ∧ 233 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 21, by decide, by decide⟩
private theorem exists_234 :
    ∃ x y a b : ℕ, x ≤ y ∧ 234 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 21, by decide, by decide⟩
private theorem exists_235 :
    ∃ x y a b : ℕ, x ≤ y ∧ 235 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 1, 21, by decide, by decide⟩
private theorem exists_236 :
    ∃ x y a b : ℕ, x ≤ y ∧ 236 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 21, by decide, by decide⟩
private theorem exists_237 :
    ∃ x y a b : ℕ, x ≤ y ∧ 237 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 9, 19, by decide, by decide⟩
private theorem exists_238 :
    ∃ x y a b : ℕ, x ≤ y ∧ 238 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 9, 19, by decide, by decide⟩
private theorem exists_239 :
    ∃ x y a b : ℕ, x ≤ y ∧ 239 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 21, by decide, by decide⟩
private theorem exists_240 :
    ∃ x y a b : ℕ, x ≤ y ∧ 240 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 7, 20, by decide, by decide⟩
private theorem exists_241 :
    ∃ x y a b : ℕ, x ≤ y ∧ 241 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 7, 20, by decide, by decide⟩
private theorem exists_242 :
    ∃ x y a b : ℕ, x ≤ y ∧ 242 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 15, 15, by decide, by decide⟩
private theorem exists_243 :
    ∃ x y a b : ℕ, x ≤ y ∧ 243 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 21, by decide, by decide⟩
private theorem exists_244 :
    ∃ x y a b : ℕ, x ≤ y ∧ 244 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 21, by decide, by decide⟩
private theorem exists_245 :
    ∃ x y a b : ℕ, x ≤ y ∧ 245 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 4, 21, by decide, by decide⟩
private theorem exists_246 :
    ∃ x y a b : ℕ, x ≤ y ∧ 246 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 13, 17, by decide, by decide⟩
private theorem exists_247 :
    ∃ x y a b : ℕ, x ≤ y ∧ 247 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 10, 19, by decide, by decide⟩
private theorem exists_248 :
    ∃ x y a b : ℕ, x ≤ y ∧ 248 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 21, by decide, by decide⟩
private theorem exists_249 :
    ∃ x y a b : ℕ, x ≤ y ∧ 249 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 21, by decide, by decide⟩
private theorem exists_250 :
    ∃ x y a b : ℕ, x ≤ y ∧ 250 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 5, 21, by decide, by decide⟩
private theorem exists_251 :
    ∃ x y a b : ℕ, x ≤ y ∧ 251 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 12, 18, by decide, by decide⟩
private theorem exists_252 :
    ∃ x y a b : ℕ, x ≤ y ∧ 252 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 12, 18, by decide, by decide⟩
private theorem exists_253 :
    ∃ x y a b : ℕ, x ≤ y ∧ 253 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 12, 18, by decide, by decide⟩
private theorem exists_254 :
    ∃ x y a b : ℕ, x ≤ y ∧ 254 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 6, 21, by decide, by decide⟩
private theorem exists_255 :
    ∃ x y a b : ℕ, x ≤ y ∧ 255 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 22, by decide, by decide⟩
private theorem exists_256 :
    ∃ x y a b : ℕ, x ≤ y ∧ 256 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 22, by decide, by decide⟩
private theorem exists_257 :
    ∃ x y a b : ℕ, x ≤ y ∧ 257 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 9, 20, by decide, by decide⟩
private theorem exists_258 :
    ∃ x y a b : ℕ, x ≤ y ∧ 258 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 22, by decide, by decide⟩
private theorem exists_259 :
    ∃ x y a b : ℕ, x ≤ y ∧ 259 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 2, 22, by decide, by decide⟩
private theorem exists_260 :
    ∃ x y a b : ℕ, x ≤ y ∧ 260 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 14, 17, by decide, by decide⟩
private theorem exists_261 :
    ∃ x y a b : ℕ, x ≤ y ∧ 261 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 22, by decide, by decide⟩
private theorem exists_262 :
    ∃ x y a b : ℕ, x ≤ y ∧ 262 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 3, 22, by decide, by decide⟩
private theorem exists_263 :
    ∃ x y a b : ℕ, x ≤ y ∧ 263 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 3, 22, by decide, by decide⟩
private theorem exists_264 :
    ∃ x y a b : ℕ, x ≤ y ∧ 264 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 13, 18, by decide, by decide⟩
private theorem exists_265 :
    ∃ x y a b : ℕ, x ≤ y ∧ 265 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 22, by decide, by decide⟩
private theorem exists_266 :
    ∃ x y a b : ℕ, x ≤ y ∧ 266 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 22, by decide, by decide⟩
private theorem exists_267 :
    ∃ x y a b : ℕ, x ≤ y ∧ 267 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 10, 20, by decide, by decide⟩
private theorem exists_268 :
    ∃ x y a b : ℕ, x ≤ y ∧ 268 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 10, 20, by decide, by decide⟩
private theorem exists_269 :
    ∃ x y a b : ℕ, x ≤ y ∧ 269 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 21, by decide, by decide⟩
private theorem exists_270 :
    ∃ x y a b : ℕ, x ≤ y ∧ 270 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 22, by decide, by decide⟩
private theorem exists_271 :
    ∃ x y a b : ℕ, x ≤ y ∧ 271 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 22, by decide, by decide⟩
private theorem exists_272 :
    ∃ x y a b : ℕ, x ≤ y ∧ 272 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 5, 22, by decide, by decide⟩
private theorem exists_273 :
    ∃ x y a b : ℕ, x ≤ y ∧ 273 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 5, 22, by decide, by decide⟩
private theorem exists_274 :
    ∃ x y a b : ℕ, x ≤ y ∧ 274 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 16, 16, by decide, by decide⟩
private theorem exists_275 :
    ∃ x y a b : ℕ, x ≤ y ∧ 275 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 15, 17, by decide, by decide⟩
private theorem exists_276 :
    ∃ x y a b : ℕ, x ≤ y ∧ 276 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 6, 22, by decide, by decide⟩
private theorem exists_277 :
    ∃ x y a b : ℕ, x ≤ y ∧ 277 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 6, 22, by decide, by decide⟩
private theorem exists_278 :
    ∃ x y a b : ℕ, x ≤ y ∧ 278 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 23, by decide, by decide⟩
private theorem exists_279 :
    ∃ x y a b : ℕ, x ≤ y ∧ 279 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 23, by decide, by decide⟩
private theorem exists_280 :
    ∃ x y a b : ℕ, x ≤ y ∧ 280 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 1, 23, by decide, by decide⟩
private theorem exists_281 :
    ∃ x y a b : ℕ, x ≤ y ∧ 281 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 23, by decide, by decide⟩
private theorem exists_282 :
    ∃ x y a b : ℕ, x ≤ y ∧ 282 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 2, 23, by decide, by decide⟩
private theorem exists_283 :
    ∃ x y a b : ℕ, x ≤ y ∧ 283 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 7, 22, by decide, by decide⟩
private theorem exists_284 :
    ∃ x y a b : ℕ, x ≤ y ∧ 284 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 23, by decide, by decide⟩
private theorem exists_285 :
    ∃ x y a b : ℕ, x ≤ y ∧ 285 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 3, 23, by decide, by decide⟩
private theorem exists_286 :
    ∃ x y a b : ℕ, x ≤ y ∧ 286 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 3, 23, by decide, by decide⟩
private theorem exists_287 :
    ∃ x y a b : ℕ, x ≤ y ∧ 287 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 3, 23, by decide, by decide⟩
private theorem exists_288 :
    ∃ x y a b : ℕ, x ≤ y ∧ 288 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 23, by decide, by decide⟩
private theorem exists_289 :
    ∃ x y a b : ℕ, x ≤ y ∧ 289 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 23, by decide, by decide⟩
private theorem exists_290 :
    ∃ x y a b : ℕ, x ≤ y ∧ 290 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 12, 20, by decide, by decide⟩
private theorem exists_291 :
    ∃ x y a b : ℕ, x ≤ y ∧ 291 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 22, by decide, by decide⟩
private theorem exists_292 :
    ∃ x y a b : ℕ, x ≤ y ∧ 292 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 8, 22, by decide, by decide⟩
private theorem exists_293 :
    ∃ x y a b : ℕ, x ≤ y ∧ 293 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 23, by decide, by decide⟩
private theorem exists_294 :
    ∃ x y a b : ℕ, x ≤ y ∧ 294 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 23, by decide, by decide⟩
private theorem exists_295 :
    ∃ x y a b : ℕ, x ≤ y ∧ 295 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 5, 23, by decide, by decide⟩
private theorem exists_296 :
    ∃ x y a b : ℕ, x ≤ y ∧ 296 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 5, 23, by decide, by decide⟩
private theorem exists_297 :
    ∃ x y a b : ℕ, x ≤ y ∧ 297 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 14, 19, by decide, by decide⟩
private theorem exists_298 :
    ∃ x y a b : ℕ, x ≤ y ∧ 298 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 14, 19, by decide, by decide⟩
private theorem exists_299 :
    ∃ x y a b : ℕ, x ≤ y ∧ 299 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 6, 23, by decide, by decide⟩
private theorem exists_300 :
    ∃ x y a b : ℕ, x ≤ y ∧ 300 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 9, 22, by decide, by decide⟩
private theorem exists_301 :
    ∃ x y a b : ℕ, x ≤ y ∧ 301 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 9, 22, by decide, by decide⟩
private theorem exists_302 :
    ∃ x y a b : ℕ, x ≤ y ∧ 302 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 24, by decide, by decide⟩
private theorem exists_303 :
    ∃ x y a b : ℕ, x ≤ y ∧ 303 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 24, by decide, by decide⟩
private theorem exists_304 :
    ∃ x y a b : ℕ, x ≤ y ∧ 304 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 1, 24, by decide, by decide⟩
private theorem exists_305 :
    ∃ x y a b : ℕ, x ≤ y ∧ 305 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 24, by decide, by decide⟩
private theorem exists_306 :
    ∃ x y a b : ℕ, x ≤ y ∧ 306 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 7, 23, by decide, by decide⟩
private theorem exists_307 :
    ∃ x y a b : ℕ, x ≤ y ∧ 307 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 7, 23, by decide, by decide⟩
private theorem exists_308 :
    ∃ x y a b : ℕ, x ≤ y ∧ 308 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 24, by decide, by decide⟩
private theorem exists_309 :
    ∃ x y a b : ℕ, x ≤ y ∧ 309 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 16, 18, by decide, by decide⟩
private theorem exists_310 :
    ∃ x y a b : ℕ, x ≤ y ∧ 310 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 10, 22, by decide, by decide⟩
private theorem exists_311 :
    ∃ x y a b : ℕ, x ≤ y ∧ 311 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 12, 21, by decide, by decide⟩
private theorem exists_312 :
    ∃ x y a b : ℕ, x ≤ y ∧ 312 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 24, by decide, by decide⟩
private theorem exists_313 :
    ∃ x y a b : ℕ, x ≤ y ∧ 313 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 4, 24, by decide, by decide⟩
private theorem exists_314 :
    ∃ x y a b : ℕ, x ≤ y ∧ 314 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 23, by decide, by decide⟩
private theorem exists_315 :
    ∃ x y a b : ℕ, x ≤ y ∧ 315 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 8, 23, by decide, by decide⟩
private theorem exists_316 :
    ∃ x y a b : ℕ, x ≤ y ∧ 316 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 8, 23, by decide, by decide⟩
private theorem exists_317 :
    ∃ x y a b : ℕ, x ≤ y ∧ 317 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 24, by decide, by decide⟩
private theorem exists_318 :
    ∃ x y a b : ℕ, x ≤ y ∧ 318 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 24, by decide, by decide⟩
private theorem exists_319 :
    ∃ x y a b : ℕ, x ≤ y ∧ 319 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 5, 24, by decide, by decide⟩
private theorem exists_320 :
    ∃ x y a b : ℕ, x ≤ y ∧ 320 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 5, 24, by decide, by decide⟩
private theorem exists_321 :
    ∃ x y a b : ℕ, x ≤ y ∧ 321 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 11, 22, by decide, by decide⟩
private theorem exists_322 :
    ∃ x y a b : ℕ, x ≤ y ∧ 322 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 11, 22, by decide, by decide⟩
private theorem exists_323 :
    ∃ x y a b : ℕ, x ≤ y ∧ 323 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 6, 24, by decide, by decide⟩
private theorem exists_324 :
    ∃ x y a b : ℕ, x ≤ y ∧ 324 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 13, 21, by decide, by decide⟩
private theorem exists_325 :
    ∃ x y a b : ℕ, x ≤ y ∧ 325 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 13, 21, by decide, by decide⟩
private theorem exists_326 :
    ∃ x y a b : ℕ, x ≤ y ∧ 326 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 17, 18, by decide, by decide⟩
private theorem exists_327 :
    ∃ x y a b : ℕ, x ≤ y ∧ 327 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 0, 25, by decide, by decide⟩
private theorem exists_328 :
    ∃ x y a b : ℕ, x ≤ y ∧ 328 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 1, 25, by decide, by decide⟩
private theorem exists_329 :
    ∃ x y a b : ℕ, x ≤ y ∧ 329 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 1, 25, by decide, by decide⟩
private theorem exists_330 :
    ∃ x y a b : ℕ, x ≤ y ∧ 330 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 2, 25, by decide, by decide⟩
private theorem exists_331 :
    ∃ x y a b : ℕ, x ≤ y ∧ 331 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 2, 25, by decide, by decide⟩
private theorem exists_332 :
    ∃ x y a b : ℕ, x ≤ y ∧ 332 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 15, 20, by decide, by decide⟩
private theorem exists_333 :
    ∃ x y a b : ℕ, x ≤ y ∧ 333 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 3, 25, by decide, by decide⟩
private theorem exists_334 :
    ∃ x y a b : ℕ, x ≤ y ∧ 334 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 3, 25, by decide, by decide⟩
private theorem exists_335 :
    ∃ x y a b : ℕ, x ≤ y ∧ 335 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 3, 25, by decide, by decide⟩
private theorem exists_336 :
    ∃ x y a b : ℕ, x ≤ y ∧ 336 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 3, 25, by decide, by decide⟩
private theorem exists_337 :
    ∃ x y a b : ℕ, x ≤ y ∧ 337 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 4, 25, by decide, by decide⟩
private theorem exists_338 :
    ∃ x y a b : ℕ, x ≤ y ∧ 338 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 8, 24, by decide, by decide⟩
private theorem exists_339 :
    ∃ x y a b : ℕ, x ≤ y ∧ 339 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 8, 24, by decide, by decide⟩
private theorem exists_340 :
    ∃ x y a b : ℕ, x ≤ y ∧ 340 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 8, 24, by decide, by decide⟩
private theorem exists_341 :
    ∃ x y a b : ℕ, x ≤ y ∧ 341 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 2, 8, 24, by decide, by decide⟩
private theorem exists_342 :
    ∃ x y a b : ℕ, x ≤ y ∧ 342 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 5, 25, by decide, by decide⟩
private theorem exists_343 :
    ∃ x y a b : ℕ, x ≤ y ∧ 343 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 5, 25, by decide, by decide⟩
private theorem exists_344 :
    ∃ x y a b : ℕ, x ≤ y ∧ 344 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 11, 23, by decide, by decide⟩
private theorem exists_345 :
    ∃ x y a b : ℕ, x ≤ y ∧ 345 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 17, 19, by decide, by decide⟩
private theorem exists_346 :
    ∃ x y a b : ℕ, x ≤ y ∧ 346 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 13, 22, by decide, by decide⟩
private theorem exists_347 :
    ∃ x y a b : ℕ, x ≤ y ∧ 347 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 9, 24, by decide, by decide⟩
private theorem exists_348 :
    ∃ x y a b : ℕ, x ≤ y ∧ 348 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 0, 6, 25, by decide, by decide⟩
private theorem exists_349 :
    ∃ x y a b : ℕ, x ≤ y ∧ 349 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨0, 1, 6, 25, by decide, by decide⟩
private theorem exists_350 :
    ∃ x y a b : ℕ, x ≤ y ∧ 350 = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  refine ⟨1, 1, 6, 25, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h1 : 1 < n) :
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h1
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h1
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h1
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h1
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h1
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1
  exact exists_block_341_350 n hcut341 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 < n →
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 < n →
    ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a303235_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a303235_R1_H2_R1

