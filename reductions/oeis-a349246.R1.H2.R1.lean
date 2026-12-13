import OMAReductions.R_oeis_a349246_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is w^8+x^4+2y^4+4z^4+t(t+1). The leftover is the
  same claim for every n > 350.
-/

namespace OMA.R_oeis_a349246_R1_H2_R1

private theorem exists_201 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 201 := by
  refine ⟨0, 3, 0, 2, 7, by decide⟩
private theorem exists_202 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 202 := by
  refine ⟨0, 2, 0, 1, 13, by decide⟩
private theorem exists_203 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 203 := by
  refine ⟨0, 3, 1, 2, 7, by decide⟩
private theorem exists_204 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 204 := by
  refine ⟨0, 0, 3, 0, 6, by decide⟩
private theorem exists_205 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 205 := by
  refine ⟨0, 1, 3, 0, 6, by decide⟩
private theorem exists_206 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 206 := by
  refine ⟨0, 0, 2, 2, 10, by decide⟩
private theorem exists_207 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 207 := by
  refine ⟨0, 1, 2, 2, 10, by decide⟩
private theorem exists_208 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 208 := by
  refine ⟨0, 0, 3, 1, 6, by decide⟩
private theorem exists_209 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 209 := by
  refine ⟨0, 1, 3, 1, 6, by decide⟩
private theorem exists_210 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 210 := by
  refine ⟨0, 0, 0, 0, 14, by decide⟩
private theorem exists_211 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 211 := by
  refine ⟨0, 1, 0, 0, 14, by decide⟩
private theorem exists_212 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 212 := by
  refine ⟨0, 0, 1, 0, 14, by decide⟩
private theorem exists_213 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 213 := by
  refine ⟨0, 1, 1, 0, 14, by decide⟩
private theorem exists_214 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 214 := by
  refine ⟨0, 0, 0, 1, 14, by decide⟩
private theorem exists_215 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 215 := by
  refine ⟨0, 1, 0, 1, 14, by decide⟩
private theorem exists_216 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 216 := by
  refine ⟨0, 0, 1, 1, 14, by decide⟩
private theorem exists_217 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 217 := by
  refine ⟨0, 1, 1, 1, 14, by decide⟩
private theorem exists_218 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 218 := by
  refine ⟨0, 0, 2, 1, 13, by decide⟩
private theorem exists_219 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 219 := by
  refine ⟨0, 1, 2, 1, 13, by decide⟩
private theorem exists_220 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 220 := by
  refine ⟨0, 0, 0, 2, 12, by decide⟩
private theorem exists_221 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 221 := by
  refine ⟨0, 1, 0, 2, 12, by decide⟩
private theorem exists_222 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 222 := by
  refine ⟨0, 0, 1, 2, 12, by decide⟩
private theorem exists_223 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 223 := by
  refine ⟨0, 1, 1, 2, 12, by decide⟩
private theorem exists_224 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 224 := by
  refine ⟨0, 2, 3, 1, 6, by decide⟩
private theorem exists_225 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 225 := by
  refine ⟨1, 2, 3, 1, 6, by decide⟩
private theorem exists_226 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 226 := by
  refine ⟨0, 0, 3, 2, 0, by decide⟩
private theorem exists_227 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 227 := by
  refine ⟨0, 1, 3, 2, 0, by decide⟩
private theorem exists_228 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 228 := by
  refine ⟨0, 0, 2, 2, 11, by decide⟩
private theorem exists_229 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 229 := by
  refine ⟨0, 1, 2, 2, 11, by decide⟩
private theorem exists_230 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 230 := by
  refine ⟨0, 2, 0, 1, 14, by decide⟩
private theorem exists_231 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 231 := by
  refine ⟨1, 2, 0, 1, 14, by decide⟩
private theorem exists_232 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 232 := by
  refine ⟨0, 0, 3, 2, 2, by decide⟩
private theorem exists_233 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 233 := by
  refine ⟨0, 1, 3, 2, 2, by decide⟩
private theorem exists_234 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 234 := by
  refine ⟨0, 0, 3, 0, 8, by decide⟩
private theorem exists_235 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 235 := by
  refine ⟨0, 1, 3, 0, 8, by decide⟩
private theorem exists_236 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 236 := by
  refine ⟨0, 2, 0, 2, 12, by decide⟩
private theorem exists_237 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 237 := by
  refine ⟨0, 3, 0, 0, 12, by decide⟩
private theorem exists_238 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 238 := by
  refine ⟨0, 0, 3, 1, 8, by decide⟩
private theorem exists_239 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 239 := by
  refine ⟨0, 1, 3, 1, 8, by decide⟩
private theorem exists_240 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 240 := by
  refine ⟨0, 0, 0, 0, 15, by decide⟩
private theorem exists_241 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 241 := by
  refine ⟨0, 1, 0, 0, 15, by decide⟩
private theorem exists_242 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 242 := by
  refine ⟨0, 0, 1, 0, 15, by decide⟩
private theorem exists_243 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 243 := by
  refine ⟨0, 1, 1, 0, 15, by decide⟩
private theorem exists_244 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 244 := by
  refine ⟨0, 0, 0, 1, 15, by decide⟩
private theorem exists_245 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 245 := by
  refine ⟨0, 1, 0, 1, 15, by decide⟩
private theorem exists_246 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 246 := by
  refine ⟨0, 0, 0, 2, 13, by decide⟩
private theorem exists_247 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 247 := by
  refine ⟨0, 1, 0, 2, 13, by decide⟩
private theorem exists_248 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 248 := by
  refine ⟨0, 0, 1, 2, 13, by decide⟩
private theorem exists_249 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 249 := by
  refine ⟨0, 1, 1, 2, 13, by decide⟩
private theorem exists_250 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 250 := by
  refine ⟨0, 2, 3, 0, 8, by decide⟩
private theorem exists_251 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 251 := by
  refine ⟨1, 2, 3, 0, 8, by decide⟩
private theorem exists_252 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 252 := by
  refine ⟨0, 0, 2, 2, 12, by decide⟩
private theorem exists_253 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 253 := by
  refine ⟨0, 1, 2, 2, 12, by decide⟩
private theorem exists_254 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 254 := by
  refine ⟨0, 2, 3, 1, 8, by decide⟩
private theorem exists_255 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 255 := by
  refine ⟨0, 3, 0, 2, 10, by decide⟩
private theorem exists_256 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 256 := by
  refine ⟨0, 0, 3, 1, 9, by decide⟩
private theorem exists_257 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 257 := by
  refine ⟨0, 1, 3, 1, 9, by decide⟩
private theorem exists_258 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 258 := by
  refine ⟨0, 2, 1, 0, 15, by decide⟩
private theorem exists_259 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 259 := by
  refine ⟨0, 3, 3, 1, 3, by decide⟩
private theorem exists_260 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 260 := by
  refine ⟨0, 2, 0, 1, 15, by decide⟩
private theorem exists_261 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 261 := by
  refine ⟨1, 2, 0, 1, 15, by decide⟩
private theorem exists_262 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 262 := by
  refine ⟨0, 2, 0, 2, 13, by decide⟩
private theorem exists_263 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 263 := by
  refine ⟨0, 3, 0, 0, 13, by decide⟩
private theorem exists_264 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 264 := by
  refine ⟨0, 2, 1, 2, 13, by decide⟩
private theorem exists_265 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 265 := by
  refine ⟨0, 3, 1, 0, 13, by decide⟩
private theorem exists_266 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 266 := by
  refine ⟨0, 4, 0, 1, 2, by decide⟩
private theorem exists_267 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 267 := by
  refine ⟨0, 3, 0, 1, 13, by decide⟩
private theorem exists_268 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 268 := by
  refine ⟨0, 0, 3, 2, 6, by decide⟩
private theorem exists_269 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 269 := by
  refine ⟨0, 1, 3, 2, 6, by decide⟩
private theorem exists_270 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 270 := by
  refine ⟨0, 4, 1, 0, 3, by decide⟩
private theorem exists_271 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 271 := by
  refine ⟨1, 4, 1, 0, 3, by decide⟩
private theorem exists_272 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 272 := by
  refine ⟨0, 0, 0, 0, 16, by decide⟩
private theorem exists_273 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 273 := by
  refine ⟨0, 1, 0, 0, 16, by decide⟩
private theorem exists_274 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 274 := by
  refine ⟨0, 0, 0, 2, 14, by decide⟩
private theorem exists_275 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 275 := by
  refine ⟨0, 1, 0, 2, 14, by decide⟩
private theorem exists_276 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 276 := by
  refine ⟨0, 0, 0, 1, 16, by decide⟩
private theorem exists_277 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 277 := by
  refine ⟨0, 1, 0, 1, 16, by decide⟩
private theorem exists_278 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 278 := by
  refine ⟨0, 0, 1, 1, 16, by decide⟩
private theorem exists_279 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 279 := by
  refine ⟨0, 1, 1, 1, 16, by decide⟩
private theorem exists_280 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 280 := by
  refine ⟨0, 4, 0, 1, 4, by decide⟩
private theorem exists_281 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 281 := by
  refine ⟨1, 4, 0, 1, 4, by decide⟩
private theorem exists_282 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 282 := by
  refine ⟨0, 0, 3, 2, 7, by decide⟩
private theorem exists_283 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 283 := by
  refine ⟨0, 1, 3, 2, 7, by decide⟩
private theorem exists_284 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 284 := by
  refine ⟨0, 2, 3, 2, 6, by decide⟩
private theorem exists_285 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 285 := by
  refine ⟨0, 3, 3, 0, 6, by decide⟩
private theorem exists_286 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 286 := by
  refine ⟨0, 4, 0, 0, 5, by decide⟩
private theorem exists_287 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 287 := by
  refine ⟨0, 3, 2, 2, 10, by decide⟩
private theorem exists_288 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 288 := by
  refine ⟨0, 2, 0, 0, 16, by decide⟩
private theorem exists_289 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 289 := by
  refine ⟨0, 3, 3, 1, 6, by decide⟩
private theorem exists_290 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 290 := by
  refine ⟨0, 2, 0, 2, 14, by decide⟩
private theorem exists_291 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 291 := by
  refine ⟨0, 3, 0, 0, 14, by decide⟩
private theorem exists_292 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 292 := by
  refine ⟨0, 2, 0, 1, 16, by decide⟩
private theorem exists_293 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 293 := by
  refine ⟨0, 3, 1, 0, 14, by decide⟩
private theorem exists_294 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 294 := by
  refine ⟨0, 0, 3, 0, 11, by decide⟩
private theorem exists_295 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 295 := by
  refine ⟨0, 1, 3, 0, 11, by decide⟩
private theorem exists_296 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 296 := by
  refine ⟨1, 1, 3, 0, 11, by decide⟩
private theorem exists_297 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 297 := by
  refine ⟨0, 3, 1, 1, 14, by decide⟩
private theorem exists_298 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 298 := by
  refine ⟨0, 0, 3, 1, 11, by decide⟩
private theorem exists_299 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 299 := by
  refine ⟨0, 1, 3, 1, 11, by decide⟩
private theorem exists_300 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 300 := by
  refine ⟨0, 4, 1, 0, 6, by decide⟩
private theorem exists_301 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 301 := by
  refine ⟨0, 3, 0, 2, 12, by decide⟩
private theorem exists_302 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 302 := by
  refine ⟨0, 4, 0, 1, 6, by decide⟩
private theorem exists_303 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 303 := by
  refine ⟨0, 3, 1, 2, 12, by decide⟩
private theorem exists_304 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 304 := by
  refine ⟨0, 0, 0, 2, 15, by decide⟩
private theorem exists_305 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 305 := by
  refine ⟨0, 1, 0, 2, 15, by decide⟩
private theorem exists_306 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 306 := by
  refine ⟨0, 0, 0, 0, 17, by decide⟩
private theorem exists_307 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 307 := by
  refine ⟨0, 1, 0, 0, 17, by decide⟩
private theorem exists_308 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 308 := by
  refine ⟨0, 0, 1, 0, 17, by decide⟩
private theorem exists_309 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 309 := by
  refine ⟨0, 1, 1, 0, 17, by decide⟩
private theorem exists_310 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 310 := by
  refine ⟨0, 0, 0, 1, 17, by decide⟩
private theorem exists_311 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 311 := by
  refine ⟨0, 1, 0, 1, 17, by decide⟩
private theorem exists_312 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 312 := by
  refine ⟨0, 0, 1, 1, 17, by decide⟩
private theorem exists_313 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 313 := by
  refine ⟨0, 1, 1, 1, 17, by decide⟩
private theorem exists_314 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 314 := by
  refine ⟨0, 2, 3, 1, 11, by decide⟩
private theorem exists_315 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 315 := by
  refine ⟨0, 3, 3, 0, 8, by decide⟩
private theorem exists_316 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 316 := by
  refine ⟨0, 0, 3, 2, 9, by decide⟩
private theorem exists_317 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 317 := by
  refine ⟨0, 1, 3, 2, 9, by decide⟩
private theorem exists_318 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 318 := by
  refine ⟨0, 0, 3, 0, 12, by decide⟩
private theorem exists_319 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 319 := by
  refine ⟨0, 1, 3, 0, 12, by decide⟩
private theorem exists_320 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 320 := by
  refine ⟨0, 2, 0, 2, 15, by decide⟩
private theorem exists_321 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 321 := by
  refine ⟨0, 3, 0, 0, 15, by decide⟩
private theorem exists_322 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 322 := by
  refine ⟨0, 0, 3, 1, 12, by decide⟩
private theorem exists_323 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 323 := by
  refine ⟨0, 1, 3, 1, 12, by decide⟩
private theorem exists_324 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 324 := by
  refine ⟨0, 0, 0, 3, 0, by decide⟩
private theorem exists_325 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 325 := by
  refine ⟨0, 1, 0, 3, 0, by decide⟩
private theorem exists_326 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 326 := by
  refine ⟨0, 0, 0, 3, 1, by decide⟩
private theorem exists_327 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 327 := by
  refine ⟨0, 1, 0, 3, 1, by decide⟩
private theorem exists_328 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 328 := by
  refine ⟨0, 0, 1, 3, 1, by decide⟩
private theorem exists_329 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 329 := by
  refine ⟨0, 1, 1, 3, 1, by decide⟩
private theorem exists_330 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 330 := by
  refine ⟨0, 0, 0, 3, 2, by decide⟩
private theorem exists_331 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 331 := by
  refine ⟨0, 1, 0, 3, 2, by decide⟩
private theorem exists_332 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 332 := by
  refine ⟨0, 0, 1, 3, 2, by decide⟩
private theorem exists_333 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 333 := by
  refine ⟨0, 1, 1, 3, 2, by decide⟩
private theorem exists_334 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 334 := by
  refine ⟨0, 2, 3, 0, 12, by decide⟩
private theorem exists_335 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 335 := by
  refine ⟨1, 2, 3, 0, 12, by decide⟩
private theorem exists_336 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 336 := by
  refine ⟨0, 0, 0, 2, 16, by decide⟩
private theorem exists_337 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 337 := by
  refine ⟨0, 1, 0, 2, 16, by decide⟩
private theorem exists_338 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 338 := by
  refine ⟨0, 0, 1, 2, 16, by decide⟩
private theorem exists_339 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 339 := by
  refine ⟨0, 1, 1, 2, 16, by decide⟩
private theorem exists_340 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 340 := by
  refine ⟨0, 2, 0, 3, 0, by decide⟩
private theorem exists_341 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 341 := by
  refine ⟨1, 2, 0, 3, 0, by decide⟩
private theorem exists_342 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 342 := by
  refine ⟨0, 0, 0, 0, 18, by decide⟩
private theorem exists_343 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 343 := by
  refine ⟨0, 1, 0, 0, 18, by decide⟩
private theorem exists_344 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 344 := by
  refine ⟨0, 0, 0, 3, 4, by decide⟩
private theorem exists_345 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 345 := by
  refine ⟨0, 1, 0, 3, 4, by decide⟩
private theorem exists_346 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 346 := by
  refine ⟨0, 0, 0, 1, 18, by decide⟩
private theorem exists_347 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 347 := by
  refine ⟨0, 1, 0, 1, 18, by decide⟩
private theorem exists_348 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 348 := by
  refine ⟨0, 0, 1, 1, 18, by decide⟩
private theorem exists_349 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 349 := by
  refine ⟨0, 1, 1, 1, 18, by decide⟩
private theorem exists_350 :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = 350 := by
  refine ⟨0, 4, 0, 1, 9, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) :
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221)
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241)
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261)
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281)
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301)
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  exact exists_block_341_350 n hcut341 hhi

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 →
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 350 < n →
    ∃ w x y z t : ℕ, w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1) = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a349246_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a349246_R1_H2_R1

