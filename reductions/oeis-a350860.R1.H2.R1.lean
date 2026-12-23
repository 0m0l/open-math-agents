import OMAReductions.R_oeis_a350860_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 satisfies 81n = 81w^4+x^4+y^2+z^2. The leftover
  is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a350860_R1_H2_R1

private theorem exists_201 :
    ∃ w x y z : ℕ, 81 * 201 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 53, 116, by decide⟩
private theorem exists_202 :
    ∃ w x y z : ℕ, 81 * 202 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 81, 99, by decide⟩
private theorem exists_203 :
    ∃ w x y z : ℕ, 81 * 203 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 79, 101, by decide⟩
private theorem exists_204 :
    ∃ w x y z : ℕ, 81 * 204 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 79, 101, by decide⟩
private theorem exists_205 :
    ∃ w x y z : ℕ, 81 * 205 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 27, 126, by decide⟩
private theorem exists_206 :
    ∃ w x y z : ℕ, 81 * 206 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 27, 126, by decide⟩
private theorem exists_207 :
    ∃ w x y z : ℕ, 81 * 207 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 27, 126, by decide⟩
private theorem exists_208 :
    ∃ w x y z : ℕ, 81 * 208 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 72, 108, by decide⟩
private theorem exists_209 :
    ∃ w x y z : ℕ, 81 * 209 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 92, 92, by decide⟩
private theorem exists_210 :
    ∃ w x y z : ℕ, 81 * 210 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 25, 128, by decide⟩
private theorem exists_211 :
    ∃ w x y z : ℕ, 81 * 211 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 31, 127, by decide⟩
private theorem exists_212 :
    ∃ w x y z : ℕ, 81 * 212 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 36, 126, by decide⟩
private theorem exists_213 :
    ∃ w x y z : ℕ, 81 * 213 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 36, 126, by decide⟩
private theorem exists_214 :
    ∃ w x y z : ℕ, 81 * 214 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 82, 103, by decide⟩
private theorem exists_215 :
    ∃ w x y z : ℕ, 81 * 215 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 82, 103, by decide⟩
private theorem exists_216 :
    ∃ w x y z : ℕ, 81 * 216 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 6, 18, 126, by decide⟩
private theorem exists_217 :
    ∃ w x y z : ℕ, 81 * 217 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 26, 130, by decide⟩
private theorem exists_218 :
    ∃ w x y z : ℕ, 81 * 218 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 63, 117, by decide⟩
private theorem exists_219 :
    ∃ w x y z : ℕ, 81 * 219 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 7, 133, by decide⟩
private theorem exists_220 :
    ∃ w x y z : ℕ, 81 * 220 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 7, 133, by decide⟩
private theorem exists_221 :
    ∃ w x y z : ℕ, 81 * 221 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 45, 126, by decide⟩
private theorem exists_222 :
    ∃ w x y z : ℕ, 81 * 222 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 5, 134, by decide⟩
private theorem exists_223 :
    ∃ w x y z : ℕ, 81 * 223 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 5, 134, by decide⟩
private theorem exists_224 :
    ∃ w x y z : ℕ, 81 * 224 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 6, 72, 108, by decide⟩
private theorem exists_225 :
    ∃ w x y z : ℕ, 81 * 225 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 0, 135, by decide⟩
private theorem exists_226 :
    ∃ w x y z : ℕ, 81 * 226 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 9, 135, by decide⟩
private theorem exists_227 :
    ∃ w x y z : ℕ, 81 * 227 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 35, 131, by decide⟩
private theorem exists_228 :
    ∃ w x y z : ℕ, 81 * 228 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 4, 16, 134, by decide⟩
private theorem exists_229 :
    ∃ w x y z : ℕ, 81 * 229 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 18, 135, by decide⟩
private theorem exists_230 :
    ∃ w x y z : ℕ, 81 * 230 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 50, 127, by decide⟩
private theorem exists_231 :
    ∃ w x y z : ℕ, 81 * 231 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 50, 127, by decide⟩
private theorem exists_232 :
    ∃ w x y z : ℕ, 81 * 232 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 54, 126, by decide⟩
private theorem exists_233 :
    ∃ w x y z : ℕ, 81 * 233 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 72, 117, by decide⟩
private theorem exists_234 :
    ∃ w x y z : ℕ, 81 * 234 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 27, 135, by decide⟩
private theorem exists_235 :
    ∃ w x y z : ℕ, 81 * 235 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 27, 135, by decide⟩
private theorem exists_236 :
    ∃ w x y z : ℕ, 81 * 236 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 27, 135, by decide⟩
private theorem exists_237 :
    ∃ w x y z : ℕ, 81 * 237 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 35, 134, by decide⟩
private theorem exists_238 :
    ∃ w x y z : ℕ, 81 * 238 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 46, 131, by decide⟩
private theorem exists_239 :
    ∃ w x y z : ℕ, 81 * 239 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 46, 131, by decide⟩
private theorem exists_240 :
    ∃ w x y z : ℕ, 81 * 240 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨2, 6, 72, 108, by decide⟩
private theorem exists_241 :
    ∃ w x y z : ℕ, 81 * 241 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 36, 135, by decide⟩
private theorem exists_242 :
    ∃ w x y z : ℕ, 81 * 242 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 99, 99, by decide⟩
private theorem exists_243 :
    ∃ w x y z : ℕ, 81 * 243 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 19, 139, by decide⟩
private theorem exists_244 :
    ∃ w x y z : ℕ, 81 * 244 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 90, 108, by decide⟩
private theorem exists_245 :
    ∃ w x y z : ℕ, 81 * 245 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 63, 126, by decide⟩
private theorem exists_246 :
    ∃ w x y z : ℕ, 81 * 246 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 34, 137, by decide⟩
private theorem exists_247 :
    ∃ w x y z : ℕ, 81 * 247 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 34, 137, by decide⟩
private theorem exists_248 :
    ∃ w x y z : ℕ, 81 * 248 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 46, 134, by decide⟩
private theorem exists_249 :
    ∃ w x y z : ℕ, 81 * 249 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 2, 142, by decide⟩
private theorem exists_250 :
    ∃ w x y z : ℕ, 81 * 250 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 45, 135, by decide⟩
private theorem exists_251 :
    ∃ w x y z : ℕ, 81 * 251 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 45, 135, by decide⟩
private theorem exists_252 :
    ∃ w x y z : ℕ, 81 * 252 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 45, 135, by decide⟩
private theorem exists_253 :
    ∃ w x y z : ℕ, 81 * 253 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 34, 139, by decide⟩
private theorem exists_254 :
    ∃ w x y z : ℕ, 81 * 254 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 5, 82, 115, by decide⟩
private theorem exists_255 :
    ∃ w x y z : ℕ, 81 * 255 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 5, 82, 115, by decide⟩
private theorem exists_256 :
    ∃ w x y z : ℕ, 81 * 256 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 0, 144, by decide⟩
private theorem exists_257 :
    ∃ w x y z : ℕ, 81 * 257 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 9, 144, by decide⟩
private theorem exists_258 :
    ∃ w x y z : ℕ, 81 * 258 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 49, 136, by decide⟩
private theorem exists_259 :
    ∃ w x y z : ℕ, 81 * 259 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 23, 143, by decide⟩
private theorem exists_260 :
    ∃ w x y z : ℕ, 81 * 260 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 18, 144, by decide⟩
private theorem exists_261 :
    ∃ w x y z : ℕ, 81 * 261 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 54, 135, by decide⟩
private theorem exists_262 :
    ∃ w x y z : ℕ, 81 * 262 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 14, 145, by decide⟩
private theorem exists_263 :
    ∃ w x y z : ℕ, 81 * 263 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 14, 145, by decide⟩
private theorem exists_264 :
    ∃ w x y z : ℕ, 81 * 264 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 8, 58, 118, by decide⟩
private theorem exists_265 :
    ∃ w x y z : ℕ, 81 * 265 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 27, 144, by decide⟩
private theorem exists_266 :
    ∃ w x y z : ℕ, 81 * 266 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 47, 139, by decide⟩
private theorem exists_267 :
    ∃ w x y z : ℕ, 81 * 267 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 5, 41, 139, by decide⟩
private theorem exists_268 :
    ∃ w x y z : ℕ, 81 * 268 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 5, 41, 139, by decide⟩
private theorem exists_269 :
    ∃ w x y z : ℕ, 81 * 269 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 90, 117, by decide⟩
private theorem exists_270 :
    ∃ w x y z : ℕ, 81 * 270 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 90, 117, by decide⟩
private theorem exists_271 :
    ∃ w x y z : ℕ, 81 * 271 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 90, 117, by decide⟩
private theorem exists_272 :
    ∃ w x y z : ℕ, 81 * 272 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 36, 144, by decide⟩
private theorem exists_273 :
    ∃ w x y z : ℕ, 81 * 273 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 36, 144, by decide⟩
private theorem exists_274 :
    ∃ w x y z : ℕ, 81 * 274 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 63, 135, by decide⟩
private theorem exists_275 :
    ∃ w x y z : ℕ, 81 * 275 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 63, 135, by decide⟩
private theorem exists_276 :
    ∃ w x y z : ℕ, 81 * 276 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 32, 146, by decide⟩
private theorem exists_277 :
    ∃ w x y z : ℕ, 81 * 277 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 81, 126, by decide⟩
private theorem exists_278 :
    ∃ w x y z : ℕ, 81 * 278 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 81, 126, by decide⟩
private theorem exists_279 :
    ∃ w x y z : ℕ, 81 * 279 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 81, 126, by decide⟩
private theorem exists_280 :
    ∃ w x y z : ℕ, 81 * 280 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 50, 142, by decide⟩
private theorem exists_281 :
    ∃ w x y z : ℕ, 81 * 281 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 45, 144, by decide⟩
private theorem exists_282 :
    ∃ w x y z : ℕ, 81 * 282 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 5, 151, by decide⟩
private theorem exists_283 :
    ∃ w x y z : ℕ, 81 * 283 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 11, 151, by decide⟩
private theorem exists_284 :
    ∃ w x y z : ℕ, 81 * 284 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 11, 151, by decide⟩
private theorem exists_285 :
    ∃ w x y z : ℕ, 81 * 285 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 4, 77, 130, by decide⟩
private theorem exists_286 :
    ∃ w x y z : ℕ, 81 * 286 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 43, 146, by decide⟩
private theorem exists_287 :
    ∃ w x y z : ℕ, 81 * 287 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 43, 146, by decide⟩
private theorem exists_288 :
    ∃ w x y z : ℕ, 81 * 288 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 108, 108, by decide⟩
private theorem exists_289 :
    ∃ w x y z : ℕ, 81 * 289 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 0, 153, by decide⟩
private theorem exists_290 :
    ∃ w x y z : ℕ, 81 * 290 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 9, 153, by decide⟩
private theorem exists_291 :
    ∃ w x y z : ℕ, 81 * 291 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 37, 149, by decide⟩
private theorem exists_292 :
    ∃ w x y z : ℕ, 81 * 292 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 54, 144, by decide⟩
private theorem exists_293 :
    ∃ w x y z : ℕ, 81 * 293 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 18, 153, by decide⟩
private theorem exists_294 :
    ∃ w x y z : ℕ, 81 * 294 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 58, 143, by decide⟩
private theorem exists_295 :
    ∃ w x y z : ℕ, 81 * 295 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 58, 143, by decide⟩
private theorem exists_296 :
    ∃ w x y z : ℕ, 81 * 296 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 90, 126, by decide⟩
private theorem exists_297 :
    ∃ w x y z : ℕ, 81 * 297 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 4, 155, by decide⟩
private theorem exists_298 :
    ∃ w x y z : ℕ, 81 * 298 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 27, 153, by decide⟩
private theorem exists_299 :
    ∃ w x y z : ℕ, 81 * 299 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 107, 113, by decide⟩
private theorem exists_300 :
    ∃ w x y z : ℕ, 81 * 300 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 107, 113, by decide⟩
private theorem exists_301 :
    ∃ w x y z : ℕ, 81 * 301 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 4, 10, 155, by decide⟩
private theorem exists_302 :
    ∃ w x y z : ℕ, 81 * 302 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 94, 125, by decide⟩
private theorem exists_303 :
    ∃ w x y z : ℕ, 81 * 303 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 94, 125, by decide⟩
private theorem exists_304 :
    ∃ w x y z : ℕ, 81 * 304 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 52, 148, by decide⟩
private theorem exists_305 :
    ∃ w x y z : ℕ, 81 * 305 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 36, 153, by decide⟩
private theorem exists_306 :
    ∃ w x y z : ℕ, 81 * 306 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 81, 135, by decide⟩
private theorem exists_307 :
    ∃ w x y z : ℕ, 81 * 307 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 29, 155, by decide⟩
private theorem exists_308 :
    ∃ w x y z : ℕ, 81 * 308 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 4, 106, 116, by decide⟩
private theorem exists_309 :
    ∃ w x y z : ℕ, 81 * 309 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 8, 158, by decide⟩
private theorem exists_310 :
    ∃ w x y z : ℕ, 81 * 310 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 7, 103, 110, by decide⟩
private theorem exists_311 :
    ∃ w x y z : ℕ, 81 * 311 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 7, 103, 110, by decide⟩
private theorem exists_312 :
    ∃ w x y z : ℕ, 81 * 312 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 6, 90, 126, by decide⟩
private theorem exists_313 :
    ∃ w x y z : ℕ, 81 * 313 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 108, 117, by decide⟩
private theorem exists_314 :
    ∃ w x y z : ℕ, 81 * 314 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 45, 153, by decide⟩
private theorem exists_315 :
    ∃ w x y z : ℕ, 81 * 315 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 67, 145, by decide⟩
private theorem exists_316 :
    ∃ w x y z : ℕ, 81 * 316 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 67, 145, by decide⟩
private theorem exists_317 :
    ∃ w x y z : ℕ, 81 * 317 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 99, 126, by decide⟩
private theorem exists_318 :
    ∃ w x y z : ℕ, 81 * 318 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 99, 126, by decide⟩
private theorem exists_319 :
    ∃ w x y z : ℕ, 81 * 319 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 99, 126, by decide⟩
private theorem exists_320 :
    ∃ w x y z : ℕ, 81 * 320 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 72, 144, by decide⟩
private theorem exists_321 :
    ∃ w x y z : ℕ, 81 * 321 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 20, 160, by decide⟩
private theorem exists_322 :
    ∃ w x y z : ℕ, 81 * 322 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 71, 145, by decide⟩
private theorem exists_323 :
    ∃ w x y z : ℕ, 81 * 323 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 5, 97, 127, by decide⟩
private theorem exists_324 :
    ∃ w x y z : ℕ, 81 * 324 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 0, 162, by decide⟩
private theorem exists_325 :
    ∃ w x y z : ℕ, 81 * 325 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 9, 162, by decide⟩
private theorem exists_326 :
    ∃ w x y z : ℕ, 81 * 326 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 22, 161, by decide⟩
private theorem exists_327 :
    ∃ w x y z : ℕ, 81 * 327 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 22, 161, by decide⟩
private theorem exists_328 :
    ∃ w x y z : ℕ, 81 * 328 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 18, 162, by decide⟩
private theorem exists_329 :
    ∃ w x y z : ℕ, 81 * 329 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 8, 163, by decide⟩
private theorem exists_330 :
    ∃ w x y z : ℕ, 81 * 330 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 52, 155, by decide⟩
private theorem exists_331 :
    ∃ w x y z : ℕ, 81 * 331 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 5, 95, 131, by decide⟩
private theorem exists_332 :
    ∃ w x y z : ℕ, 81 * 332 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 5, 95, 131, by decide⟩
private theorem exists_333 :
    ∃ w x y z : ℕ, 81 * 333 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 27, 162, by decide⟩
private theorem exists_334 :
    ∃ w x y z : ℕ, 81 * 334 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 22, 163, by decide⟩
private theorem exists_335 :
    ∃ w x y z : ℕ, 81 * 335 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 22, 163, by decide⟩
private theorem exists_336 :
    ∃ w x y z : ℕ, 81 * 336 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 40, 160, by decide⟩
private theorem exists_337 :
    ∃ w x y z : ℕ, 81 * 337 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 81, 144, by decide⟩
private theorem exists_338 :
    ∃ w x y z : ℕ, 81 * 338 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 63, 153, by decide⟩
private theorem exists_339 :
    ∃ w x y z : ℕ, 81 * 339 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 53, 157, by decide⟩
private theorem exists_340 :
    ∃ w x y z : ℕ, 81 * 340 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 36, 162, by decide⟩
private theorem exists_341 :
    ∃ w x y z : ℕ, 81 * 341 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 8, 166, by decide⟩
private theorem exists_342 :
    ∃ w x y z : ℕ, 81 * 342 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 70, 151, by decide⟩
private theorem exists_343 :
    ∃ w x y z : ℕ, 81 * 343 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 1, 70, 151, by decide⟩
private theorem exists_344 :
    ∃ w x y z : ℕ, 81 * 344 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 2, 118, 118, by decide⟩
private theorem exists_345 :
    ∃ w x y z : ℕ, 81 * 345 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 4, 100, 133, by decide⟩
private theorem exists_346 :
    ∃ w x y z : ℕ, 81 * 346 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 99, 135, by decide⟩
private theorem exists_347 :
    ∃ w x y z : ℕ, 81 * 347 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 3, 99, 135, by decide⟩
private theorem exists_348 :
    ∃ w x y z : ℕ, 81 * 348 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨1, 3, 99, 135, by decide⟩
private theorem exists_349 :
    ∃ w x y z : ℕ, 81 * 349 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 0, 45, 162, by decide⟩
private theorem exists_350 :
    ∃ w x y z : ℕ, 81 * 350 = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
  refine ⟨0, 1, 107, 130, by decide⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2 := by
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
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 350 < n →
    ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a350860_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a350860_R1_H2_R1

