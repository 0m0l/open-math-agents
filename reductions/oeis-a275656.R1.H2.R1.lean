import OMAReductions.R_oeis_a275656_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is 4^k * (1+x^2+y^2)+z^2 with x ≤ y ≤ z.
  The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a275656_R1_H2_R1

private theorem exists_201 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 201 := by
  refine ⟨0, 6, 8, 10, by decide, by decide, by decide⟩
private theorem exists_202 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 202 := by
  refine ⟨0, 1, 10, 10, by decide, by decide, by decide⟩
private theorem exists_203 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 203 := by
  refine ⟨0, 0, 9, 11, by decide, by decide, by decide⟩
private theorem exists_204 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 204 := by
  refine ⟨0, 1, 9, 11, by decide, by decide, by decide⟩
private theorem exists_205 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 205 := by
  refine ⟨0, 2, 10, 10, by decide, by decide, by decide⟩
private theorem exists_206 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 206 := by
  refine ⟨0, 5, 6, 12, by decide, by decide, by decide⟩
private theorem exists_207 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 207 := by
  refine ⟨0, 5, 9, 10, by decide, by decide, by decide⟩
private theorem exists_208 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 208 := by
  refine ⟨1, 1, 5, 10, by decide, by decide, by decide⟩
private theorem exists_209 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 209 := by
  refine ⟨0, 0, 8, 12, by decide, by decide, by decide⟩
private theorem exists_210 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 210 := by
  refine ⟨0, 8, 8, 9, by decide, by decide, by decide⟩
private theorem exists_211 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 211 := by
  refine ⟨0, 5, 8, 11, by decide, by decide, by decide⟩
private theorem exists_212 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 212 := by
  refine ⟨0, 7, 9, 9, by decide, by decide, by decide⟩
private theorem exists_213 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 213 := by
  refine ⟨0, 2, 8, 12, by decide, by decide, by decide⟩
private theorem exists_214 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 214 := by
  refine ⟨0, 7, 8, 10, by decide, by decide, by decide⟩
private theorem exists_215 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 215 := by
  refine ⟨0, 3, 6, 13, by decide, by decide, by decide⟩
private theorem exists_216 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 216 := by
  refine ⟨1, 1, 6, 8, by decide, by decide, by decide⟩
private theorem exists_217 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 217 := by
  refine ⟨0, 4, 10, 10, by decide, by decide, by decide⟩
private theorem exists_218 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 218 := by
  refine ⟨0, 6, 9, 10, by decide, by decide, by decide⟩
private theorem exists_219 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 219 := by
  refine ⟨0, 4, 9, 11, by decide, by decide, by decide⟩
private theorem exists_220 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 220 := by
  refine ⟨0, 7, 7, 11, by decide, by decide, by decide⟩
private theorem exists_221 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 221 := by
  refine ⟨1, 3, 5, 9, by decide, by decide, by decide⟩
private theorem exists_222 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 222 := by
  refine ⟨0, 6, 8, 11, by decide, by decide, by decide⟩
private theorem exists_223 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 223 := by
  refine ⟨0, 1, 10, 11, by decide, by decide, by decide⟩
private theorem exists_224 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 224 := by
  refine ⟨2, 0, 3, 8, by decide, by decide, by decide⟩
private theorem exists_225 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 225 := by
  refine ⟨0, 4, 8, 12, by decide, by decide, by decide⟩
private theorem exists_226 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 226 := by
  refine ⟨0, 5, 10, 10, by decide, by decide, by decide⟩
private theorem exists_227 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 227 := by
  refine ⟨0, 8, 9, 9, by decide, by decide, by decide⟩
private theorem exists_228 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 228 := by
  refine ⟨0, 5, 9, 11, by decide, by decide, by decide⟩
private theorem exists_229 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 229 := by
  refine ⟨0, 8, 8, 10, by decide, by decide, by decide⟩
private theorem exists_230 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 230 := by
  refine ⟨0, 6, 7, 12, by decide, by decide, by decide⟩
private theorem exists_231 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 231 := by
  refine ⟨0, 7, 9, 10, by decide, by decide, by decide⟩
private theorem exists_232 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 232 := by
  refine ⟨1, 4, 5, 8, by decide, by decide, by decide⟩
private theorem exists_233 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 233 := by
  refine ⟨0, 0, 6, 14, by decide, by decide, by decide⟩
private theorem exists_234 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 234 := by
  refine ⟨0, 5, 8, 12, by decide, by decide, by decide⟩
private theorem exists_235 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 235 := by
  refine ⟨0, 7, 8, 11, by decide, by decide, by decide⟩
private theorem exists_236 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 236 := by
  refine ⟨0, 1, 3, 15, by decide, by decide, by decide⟩
private theorem exists_237 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 237 := by
  refine ⟨0, 6, 10, 10, by decide, by decide, by decide⟩
private theorem exists_238 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 238 := by
  refine ⟨0, 4, 10, 11, by decide, by decide, by decide⟩
private theorem exists_239 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 239 := by
  refine ⟨0, 6, 9, 11, by decide, by decide, by decide⟩
private theorem exists_240 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 240 := by
  refine ⟨1, 5, 5, 6, by decide, by decide, by decide⟩
private theorem exists_241 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 241 := by
  refine ⟨1, 2, 5, 11, by decide, by decide, by decide⟩
private theorem exists_242 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 242 := by
  refine ⟨0, 4, 9, 12, by decide, by decide, by decide⟩
private theorem exists_243 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 243 := by
  refine ⟨0, 0, 11, 11, by decide, by decide, by decide⟩
private theorem exists_244 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 244 := by
  refine ⟨0, 9, 9, 9, by decide, by decide, by decide⟩
private theorem exists_245 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 245 := by
  refine ⟨0, 6, 8, 12, by decide, by decide, by decide⟩
private theorem exists_246 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 246 := by
  refine ⟨0, 8, 9, 10, by decide, by decide, by decide⟩
private theorem exists_247 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 247 := by
  refine ⟨0, 5, 10, 11, by decide, by decide, by decide⟩
private theorem exists_248 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 248 := by
  refine ⟨1, 4, 6, 6, by decide, by decide, by decide⟩
private theorem exists_249 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 249 := by
  refine ⟨0, 2, 10, 12, by decide, by decide, by decide⟩
private theorem exists_250 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 250 := by
  refine ⟨0, 7, 10, 10, by decide, by decide, by decide⟩
private theorem exists_251 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 251 := by
  refine ⟨0, 5, 9, 12, by decide, by decide, by decide⟩
private theorem exists_252 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 252 := by
  refine ⟨0, 7, 9, 11, by decide, by decide, by decide⟩
private theorem exists_253 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 253 := by
  refine ⟨1, 5, 5, 7, by decide, by decide, by decide⟩
private theorem exists_254 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 254 := by
  refine ⟨0, 3, 10, 12, by decide, by decide, by decide⟩
private theorem exists_255 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 255 := by
  refine ⟨0, 6, 7, 13, by decide, by decide, by decide⟩
private theorem exists_256 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 256 := by
  refine ⟨3, 1, 1, 8, by decide, by decide, by decide⟩
private theorem exists_257 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 257 := by
  refine ⟨0, 0, 0, 16, by decide, by decide, by decide⟩
private theorem exists_258 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 258 := by
  refine ⟨0, 6, 10, 11, by decide, by decide, by decide⟩
private theorem exists_259 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 259 := by
  refine ⟨0, 4, 11, 11, by decide, by decide, by decide⟩
private theorem exists_260 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 260 := by
  refine ⟨0, 3, 9, 13, by decide, by decide, by decide⟩
private theorem exists_261 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 261 := by
  refine ⟨0, 4, 10, 12, by decide, by decide, by decide⟩
private theorem exists_262 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 262 := by
  refine ⟨0, 6, 9, 12, by decide, by decide, by decide⟩
private theorem exists_263 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 263 := by
  refine ⟨0, 9, 9, 10, by decide, by decide, by decide⟩
private theorem exists_264 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 264 := by
  refine ⟨1, 0, 7, 8, by decide, by decide, by decide⟩
private theorem exists_265 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 265 := by
  refine ⟨0, 8, 10, 10, by decide, by decide, by decide⟩
private theorem exists_266 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 266 := by
  refine ⟨0, 0, 11, 12, by decide, by decide, by decide⟩
private theorem exists_267 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 267 := by
  refine ⟨0, 8, 9, 11, by decide, by decide, by decide⟩
private theorem exists_268 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 268 := by
  refine ⟨0, 5, 11, 11, by decide, by decide, by decide⟩
private theorem exists_269 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 269 := by
  refine ⟨0, 6, 6, 14, by decide, by decide, by decide⟩
private theorem exists_270 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 270 := by
  refine ⟨0, 5, 10, 12, by decide, by decide, by decide⟩
private theorem exists_271 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 271 := by
  refine ⟨0, 7, 10, 11, by decide, by decide, by decide⟩
private theorem exists_272 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 272 := by
  refine ⟨1, 3, 3, 14, by decide, by decide, by decide⟩
private theorem exists_273 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 273 := by
  refine ⟨0, 8, 8, 12, by decide, by decide, by decide⟩
private theorem exists_274 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 274 := by
  refine ⟨0, 2, 10, 13, by decide, by decide, by decide⟩
private theorem exists_275 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 275 := by
  refine ⟨0, 7, 9, 12, by decide, by decide, by decide⟩
private theorem exists_276 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 276 := by
  refine ⟨0, 5, 9, 13, by decide, by decide, by decide⟩
private theorem exists_277 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 277 := by
  refine ⟨0, 4, 8, 14, by decide, by decide, by decide⟩
private theorem exists_278 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 278 := by
  refine ⟨0, 0, 9, 14, by decide, by decide, by decide⟩
private theorem exists_279 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 279 := by
  refine ⟨0, 6, 11, 11, by decide, by decide, by decide⟩
private theorem exists_280 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 280 := by
  refine ⟨1, 2, 7, 8, by decide, by decide, by decide⟩
private theorem exists_281 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 281 := by
  refine ⟨0, 6, 10, 12, by decide, by decide, by decide⟩
private theorem exists_282 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 282 := by
  refine ⟨0, 9, 10, 10, by decide, by decide, by decide⟩
private theorem exists_283 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 283 := by
  refine ⟨0, 7, 8, 13, by decide, by decide, by decide⟩
private theorem exists_284 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 284 := by
  refine ⟨0, 9, 9, 11, by decide, by decide, by decide⟩
private theorem exists_285 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 285 := by
  refine ⟨1, 3, 7, 7, by decide, by decide, by decide⟩
private theorem exists_286 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 286 := by
  refine ⟨0, 8, 10, 11, by decide, by decide, by decide⟩
private theorem exists_287 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 287 := by
  refine ⟨0, 6, 9, 13, by decide, by decide, by decide⟩
private theorem exists_288 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 288 := by
  refine ⟨2, 0, 4, 4, by decide, by decide, by decide⟩
private theorem exists_289 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 289 := by
  refine ⟨0, 0, 12, 12, by decide, by decide, by decide⟩
private theorem exists_290 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 290 := by
  refine ⟨0, 8, 9, 12, by decide, by decide, by decide⟩
private theorem exists_291 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 291 := by
  refine ⟨0, 5, 11, 12, by decide, by decide, by decide⟩
private theorem exists_292 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 292 := by
  refine ⟨0, 7, 11, 11, by decide, by decide, by decide⟩
private theorem exists_293 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 293 := by
  refine ⟨0, 2, 12, 12, by decide, by decide, by decide⟩
private theorem exists_294 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 294 := by
  refine ⟨0, 7, 10, 12, by decide, by decide, by decide⟩
private theorem exists_295 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 295 := by
  refine ⟨0, 5, 10, 13, by decide, by decide, by decide⟩
private theorem exists_296 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 296 := by
  refine ⟨1, 1, 6, 12, by decide, by decide, by decide⟩
private theorem exists_297 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 297 := by
  refine ⟨0, 6, 8, 14, by decide, by decide, by decide⟩
private theorem exists_298 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 298 := by
  refine ⟨0, 3, 12, 12, by decide, by decide, by decide⟩
private theorem exists_299 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 299 := by
  refine ⟨0, 3, 8, 15, by decide, by decide, by decide⟩
private theorem exists_300 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 300 := by
  refine ⟨0, 7, 9, 13, by decide, by decide, by decide⟩
private theorem exists_301 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 301 := by
  refine ⟨0, 10, 10, 10, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 302 := by
  refine ⟨0, 6, 11, 12, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 303 := by
  refine ⟨0, 9, 10, 11, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 304 := by
  refine ⟨1, 5, 5, 10, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 305 := by
  refine ⟨0, 4, 12, 12, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 306 := by
  refine ⟨0, 6, 10, 13, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 307 := by
  refine ⟨0, 8, 11, 11, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 308 := by
  refine ⟨0, 1, 9, 15, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 309 := by
  refine ⟨0, 8, 10, 12, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 310 := by
  refine ⟨0, 7, 8, 14, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 311 := by
  refine ⟨0, 6, 7, 15, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 312 := by
  refine ⟨1, 5, 6, 8, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 313 := by
  refine ⟨0, 4, 10, 14, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 314 := by
  refine ⟨0, 5, 12, 12, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 315 := by
  refine ⟨0, 7, 11, 12, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 316 := by
  refine ⟨0, 5, 11, 13, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 317 := by
  refine ⟨1, 3, 7, 9, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 318 := by
  refine ⟨0, 2, 12, 13, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 319 := by
  refine ⟨0, 7, 10, 13, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 320 := by
  refine ⟨2, 3, 3, 4, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 321 := by
  refine ⟨0, 0, 8, 16, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 322 := by
  refine ⟨0, 10, 10, 11, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 323 := by
  refine ⟨0, 3, 12, 13, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 324 := by
  refine ⟨0, 9, 11, 11, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 325 := by
  refine ⟨0, 6, 12, 12, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 326 := by
  refine ⟨0, 9, 10, 12, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 327 := by
  refine ⟨0, 6, 11, 13, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 328 := by
  refine ⟨1, 6, 6, 6, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 329 := by
  refine ⟨0, 6, 6, 16, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 330 := by
  refine ⟨0, 8, 11, 12, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 331 := by
  refine ⟨0, 5, 7, 16, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 332 := by
  refine ⟨0, 9, 9, 13, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 333 := by
  refine ⟨0, 6, 10, 14, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 334 := by
  refine ⟨0, 8, 10, 13, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 335 := by
  refine ⟨0, 3, 10, 15, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 336 := by
  refine ⟨1, 3, 7, 10, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 337 := by
  refine ⟨0, 4, 8, 16, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 338 := by
  refine ⟨0, 7, 12, 12, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 339 := by
  refine ⟨0, 5, 12, 13, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 340 := by
  refine ⟨0, 7, 11, 13, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 341 := by
  refine ⟨0, 0, 12, 14, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 342 := by
  refine ⟨0, 8, 9, 14, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 343 := by
  refine ⟨0, 10, 11, 11, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 344 := by
  refine ⟨1, 0, 7, 12, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 345 := by
  refine ⟨0, 10, 10, 12, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 346 := by
  refine ⟨0, 7, 10, 14, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 347 := by
  refine ⟨0, 9, 11, 12, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 348 := by
  refine ⟨0, 3, 13, 13, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 349 := by
  refine ⟨1, 5, 7, 7, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 350 := by
  refine ⟨0, 6, 12, 13, by decide, by decide, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (hpos : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 0 < n →
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a275656_R1_H2_R1

