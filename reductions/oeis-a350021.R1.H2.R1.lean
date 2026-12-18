import OMAReductions.R_oeis_a350021_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 has an explicit representation
  w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n with x = y + 2 ^ k.
  The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a350021_R1_H2_R1

private theorem exists_251 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 251 :=
  ⟨0, 9, 7, 11, 1, by decide, by decide⟩
private theorem exists_252 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 252 :=
  ⟨1, 9, 7, 11, 1, by decide, by decide⟩
private theorem exists_253 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 253 :=
  ⟨0, 12, 10, 3, 1, by decide, by decide⟩
private theorem exists_254 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 254 :=
  ⟨0, 7, 6, 13, 0, by decide, by decide⟩
private theorem exists_255 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 255 :=
  ⟨1, 7, 6, 13, 0, by decide, by decide⟩
private theorem exists_256 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 256 :=
  ⟨0, 16, 0, 0, 4, by decide, by decide⟩
private theorem exists_257 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 257 :=
  ⟨0, 1, 0, 16, 0, by decide, by decide⟩
private theorem exists_258 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 258 :=
  ⟨0, 13, 5, 8, 3, by decide, by decide⟩
private theorem exists_259 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 259 :=
  ⟨0, 5, 3, 15, 1, by decide, by decide⟩
private theorem exists_260 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 260 :=
  ⟨0, 2, 0, 16, 1, by decide, by decide⟩
private theorem exists_261 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 261 :=
  ⟨0, 2, 1, 16, 0, by decide, by decide⟩
private theorem exists_262 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 262 :=
  ⟨0, 10, 9, 9, 0, by decide, by decide⟩
private theorem exists_263 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 263 :=
  ⟨1, 10, 9, 9, 0, by decide, by decide⟩
private theorem exists_264 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 264 :=
  ⟨0, 10, 8, 10, 1, by decide, by decide⟩
private theorem exists_265 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 265 :=
  ⟨0, 12, 11, 0, 0, by decide, by decide⟩
private theorem exists_266 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 266 :=
  ⟨0, 5, 4, 15, 0, by decide, by decide⟩
private theorem exists_267 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 267 :=
  ⟨1, 5, 4, 15, 0, by decide, by decide⟩
private theorem exists_268 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 268 :=
  ⟨0, 14, 6, 6, 3, by decide, by decide⟩
private theorem exists_269 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 269 :=
  ⟨0, 3, 2, 16, 0, by decide, by decide⟩
private theorem exists_270 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 270 :=
  ⟨0, 11, 10, 7, 0, by decide, by decide⟩
private theorem exists_271 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 271 :=
  ⟨1, 11, 10, 7, 0, by decide, by decide⟩
private theorem exists_272 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 272 :=
  ⟨0, 4, 0, 16, 2, by decide, by decide⟩
private theorem exists_273 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 273 :=
  ⟨0, 10, 2, 13, 3, by decide, by decide⟩
private theorem exists_274 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 274 :=
  ⟨0, 12, 11, 3, 0, by decide, by decide⟩
private theorem exists_275 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 275 :=
  ⟨0, 9, 5, 13, 2, by decide, by decide⟩
private theorem exists_276 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 276 :=
  ⟨0, 4, 2, 16, 1, by decide, by decide⟩
private theorem exists_277 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 277 :=
  ⟨0, 6, 4, 15, 1, by decide, by decide⟩
private theorem exists_278 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 278 :=
  ⟨0, 9, 1, 14, 3, by decide, by decide⟩
private theorem exists_279 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 279 :=
  ⟨1, 9, 1, 14, 3, by decide, by decide⟩
private theorem exists_280 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 280 :=
  ⟨0, 12, 10, 6, 1, by decide, by decide⟩
private theorem exists_281 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 281 :=
  ⟨0, 4, 3, 16, 0, by decide, by decide⟩
private theorem exists_282 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 282 :=
  ⟨0, 8, 7, 13, 0, by decide, by decide⟩
private theorem exists_283 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 283 :=
  ⟨0, 11, 9, 9, 1, by decide, by decide⟩
private theorem exists_284 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 284 :=
  ⟨1, 11, 9, 9, 1, by decide, by decide⟩
private theorem exists_285 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 285 :=
  ⟨0, 11, 10, 8, 0, by decide, by decide⟩
private theorem exists_286 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 286 :=
  ⟨0, 6, 5, 15, 0, by decide, by decide⟩
private theorem exists_287 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 287 :=
  ⟨1, 6, 5, 15, 0, by decide, by decide⟩
private theorem exists_288 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 288 :=
  ⟨2, 4, 0, 16, 2, by decide, by decide⟩
private theorem exists_289 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 289 :=
  ⟨0, 9, 8, 12, 0, by decide, by decide⟩
private theorem exists_290 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 290 :=
  ⟨0, 1, 0, 17, 0, by decide, by decide⟩
private theorem exists_291 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 291 :=
  ⟨0, 13, 11, 1, 1, by decide, by decide⟩
private theorem exists_292 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 292 :=
  ⟨0, 16, 0, 6, 4, by decide, by decide⟩
private theorem exists_293 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 293 :=
  ⟨0, 2, 0, 17, 1, by decide, by decide⟩
private theorem exists_294 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 294 :=
  ⟨0, 2, 1, 17, 0, by decide, by decide⟩
private theorem exists_295 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 295 :=
  ⟨1, 2, 1, 17, 0, by decide, by decide⟩
private theorem exists_296 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 296 :=
  ⟨0, 8, 6, 14, 1, by decide, by decide⟩
private theorem exists_297 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 297 :=
  ⟨0, 5, 4, 16, 0, by decide, by decide⟩
private theorem exists_298 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 298 :=
  ⟨1, 5, 4, 16, 0, by decide, by decide⟩
private theorem exists_299 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 299 :=
  ⟨0, 3, 1, 17, 1, by decide, by decide⟩
private theorem exists_300 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 300 :=
  ⟨0, 14, 10, 2, 2, by decide, by decide⟩
private theorem exists_301 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 301 :=
  ⟨0, 12, 11, 6, 0, by decide, by decide⟩
private theorem exists_302 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 302 :=
  ⟨0, 3, 2, 17, 0, by decide, by decide⟩
private theorem exists_303 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 303 :=
  ⟨1, 3, 2, 17, 0, by decide, by decide⟩
private theorem exists_304 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 304 :=
  ⟨0, 12, 4, 12, 3, by decide, by decide⟩
private theorem exists_305 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 305 :=
  ⟨0, 4, 0, 17, 2, by decide, by decide⟩
private theorem exists_306 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 306 :=
  ⟨0, 13, 11, 4, 1, by decide, by decide⟩
private theorem exists_307 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 307 :=
  ⟨0, 9, 1, 15, 3, by decide, by decide⟩
private theorem exists_308 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 308 :=
  ⟨0, 6, 4, 16, 1, by decide, by decide⟩
private theorem exists_309 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 309 :=
  ⟨0, 8, 7, 14, 0, by decide, by decide⟩
private theorem exists_310 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 310 :=
  ⟨0, 7, 6, 15, 0, by decide, by decide⟩
private theorem exists_311 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 311 :=
  ⟨1, 7, 6, 15, 0, by decide, by decide⟩
private theorem exists_312 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 312 :=
  ⟨0, 14, 10, 4, 2, by decide, by decide⟩
private theorem exists_313 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 313 :=
  ⟨0, 13, 12, 0, 0, by decide, by decide⟩
private theorem exists_314 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 314 :=
  ⟨0, 4, 3, 17, 0, by decide, by decide⟩
private theorem exists_315 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 315 :=
  ⟨0, 13, 11, 5, 1, by decide, by decide⟩
private theorem exists_316 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 316 :=
  ⟨1, 13, 11, 5, 1, by decide, by decide⟩
private theorem exists_317 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 317 :=
  ⟨0, 6, 5, 16, 0, by decide, by decide⟩
private theorem exists_318 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 318 :=
  ⟨1, 6, 5, 16, 0, by decide, by decide⟩
private theorem exists_319 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 319 :=
  ⟨3, 3, 2, 15, 0, by decide, by decide⟩
private theorem exists_320 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 320 :=
  ⟨0, 8, 0, 16, 3, by decide, by decide⟩
private theorem exists_321 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 321 :=
  ⟨0, 11, 10, 10, 0, by decide, by decide⟩
private theorem exists_322 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 322 :=
  ⟨0, 13, 12, 3, 0, by decide, by decide⟩
private theorem exists_323 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 323 :=
  ⟨0, 5, 3, 17, 1, by decide, by decide⟩
private theorem exists_324 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 324 :=
  ⟨0, 16, 8, 2, 3, by decide, by decide⟩
private theorem exists_325 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 325 :=
  ⟨0, 1, 0, 18, 0, by decide, by decide⟩
private theorem exists_326 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 326 :=
  ⟨0, 9, 7, 14, 1, by decide, by decide⟩
private theorem exists_327 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 327 :=
  ⟨1, 9, 7, 14, 1, by decide, by decide⟩
private theorem exists_328 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 328 :=
  ⟨0, 2, 0, 18, 1, by decide, by decide⟩
private theorem exists_329 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 329 :=
  ⟨0, 2, 1, 18, 0, by decide, by decide⟩
private theorem exists_330 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 330 :=
  ⟨0, 5, 4, 17, 0, by decide, by decide⟩
private theorem exists_331 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 331 :=
  ⟨0, 9, 5, 15, 2, by decide, by decide⟩
private theorem exists_332 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 332 :=
  ⟨0, 10, 6, 14, 2, by decide, by decide⟩
private theorem exists_333 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 333 :=
  ⟨0, 10, 8, 13, 1, by decide, by decide⟩
private theorem exists_334 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 334 :=
  ⟨0, 3, 1, 18, 1, by decide, by decide⟩
private theorem exists_335 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 335 :=
  ⟨1, 3, 1, 18, 1, by decide, by decide⟩
private theorem exists_336 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 336 :=
  ⟨0, 8, 4, 16, 2, by decide, by decide⟩
private theorem exists_337 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 337 :=
  ⟨0, 3, 2, 18, 0, by decide, by decide⟩
private theorem exists_338 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 338 :=
  ⟨0, 8, 7, 15, 0, by decide, by decide⟩
private theorem exists_339 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 339 :=
  ⟨0, 13, 11, 7, 1, by decide, by decide⟩
private theorem exists_340 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 340 :=
  ⟨0, 14, 12, 0, 1, by decide, by decide⟩
private theorem exists_341 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 341 :=
  ⟨0, 7, 6, 16, 0, by decide, by decide⟩
private theorem exists_342 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 342 :=
  ⟨0, 11, 10, 11, 0, by decide, by decide⟩
private theorem exists_343 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 343 :=
  ⟨1, 11, 10, 11, 0, by decide, by decide⟩
private theorem exists_344 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 344 :=
  ⟨0, 4, 2, 18, 1, by decide, by decide⟩
private theorem exists_345 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 345 :=
  ⟨0, 14, 10, 7, 2, by decide, by decide⟩
private theorem exists_346 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 346 :=
  ⟨0, 12, 11, 9, 0, by decide, by decide⟩
private theorem exists_347 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 347 :=
  ⟨0, 7, 3, 17, 2, by decide, by decide⟩
private theorem exists_348 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 348 :=
  ⟨1, 7, 3, 17, 2, by decide, by decide⟩
private theorem exists_349 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 349 :=
  ⟨0, 4, 3, 18, 0, by decide, by decide⟩
private theorem exists_350 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 350 :=
  ⟨0, 6, 5, 17, 0, by decide, by decide⟩
private theorem exists_351 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 351 :=
  ⟨1, 6, 5, 17, 0, by decide, by decide⟩
private theorem exists_352 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 352 :=
  ⟨0, 12, 8, 12, 2, by decide, by decide⟩
private theorem exists_353 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 353 :=
  ⟨0, 8, 0, 17, 3, by decide, by decide⟩
private theorem exists_354 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 354 :=
  ⟨0, 13, 11, 8, 1, by decide, by decide⟩
private theorem exists_355 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 355 :=
  ⟨0, 9, 7, 15, 1, by decide, by decide⟩
private theorem exists_356 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 356 :=
  ⟨0, 8, 6, 16, 1, by decide, by decide⟩
private theorem exists_357 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 357 :=
  ⟨1, 8, 6, 16, 1, by decide, by decide⟩
private theorem exists_358 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 358 :=
  ⟨0, 5, 3, 18, 1, by decide, by decide⟩
private theorem exists_359 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 359 :=
  ⟨1, 5, 3, 18, 1, by decide, by decide⟩
private theorem exists_360 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 360 :=
  ⟨0, 10, 8, 14, 1, by decide, by decide⟩
private theorem exists_361 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 361 :=
  ⟨0, 10, 6, 15, 2, by decide, by decide⟩
private theorem exists_362 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 362 :=
  ⟨0, 1, 0, 19, 0, by decide, by decide⟩
private theorem exists_363 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 363 :=
  ⟨0, 7, 5, 17, 1, by decide, by decide⟩
private theorem exists_364 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 364 :=
  ⟨0, 6, 2, 18, 2, by decide, by decide⟩
private theorem exists_365 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 365 :=
  ⟨0, 5, 4, 18, 0, by decide, by decide⟩
private theorem exists_366 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 366 :=
  ⟨0, 2, 1, 19, 0, by decide, by decide⟩
private theorem exists_367 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 367 :=
  ⟨1, 2, 1, 19, 0, by decide, by decide⟩
private theorem exists_368 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 368 :=
  ⟨2, 12, 8, 12, 2, by decide, by decide⟩
private theorem exists_369 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 369 :=
  ⟨0, 8, 7, 16, 0, by decide, by decide⟩
private theorem exists_370 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 370 :=
  ⟨0, 9, 8, 15, 0, by decide, by decide⟩
private theorem exists_371 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 371 :=
  ⟨0, 3, 1, 19, 1, by decide, by decide⟩
private theorem exists_372 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 372 :=
  ⟨1, 3, 1, 19, 1, by decide, by decide⟩
private theorem exists_373 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 373 :=
  ⟨3, 16, 0, 6, 4, by decide, by decide⟩
private theorem exists_374 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 374 :=
  ⟨0, 3, 2, 19, 0, by decide, by decide⟩
private theorem exists_375 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 375 :=
  ⟨1, 3, 2, 19, 0, by decide, by decide⟩
private theorem exists_376 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 376 :=
  ⟨0, 6, 4, 18, 1, by decide, by decide⟩
private theorem exists_377 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 377 :=
  ⟨0, 10, 9, 14, 0, by decide, by decide⟩
private theorem exists_378 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 378 :=
  ⟨1, 10, 9, 14, 0, by decide, by decide⟩
private theorem exists_379 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 379 :=
  ⟨0, 17, 9, 3, 3, by decide, by decide⟩
private theorem exists_380 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 380 :=
  ⟨1, 17, 9, 3, 3, by decide, by decide⟩
private theorem exists_381 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 381 :=
  ⟨0, 14, 13, 4, 0, by decide, by decide⟩
private theorem exists_382 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 382 :=
  ⟨0, 7, 3, 18, 2, by decide, by decide⟩
private theorem exists_383 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 383 :=
  ⟨1, 7, 3, 18, 2, by decide, by decide⟩
private theorem exists_384 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 384 :=
  ⟨0, 16, 8, 8, 3, by decide, by decide⟩
private theorem exists_385 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 385 :=
  ⟨0, 6, 5, 18, 0, by decide, by decide⟩
private theorem exists_386 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 386 :=
  ⟨0, 4, 3, 19, 0, by decide, by decide⟩
private theorem exists_387 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 387 :=
  ⟨0, 5, 1, 19, 2, by decide, by decide⟩
private theorem exists_388 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 388 :=
  ⟨0, 12, 10, 12, 1, by decide, by decide⟩
private theorem exists_389 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 389 :=
  ⟨0, 8, 6, 17, 1, by decide, by decide⟩
private theorem exists_390 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 390 :=
  ⟨0, 11, 10, 13, 0, by decide, by decide⟩
private theorem exists_391 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 391 :=
  ⟨1, 11, 10, 13, 0, by decide, by decide⟩
private theorem exists_392 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 392 :=
  ⟨0, 10, 6, 16, 2, by decide, by decide⟩
private theorem exists_393 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 393 :=
  ⟨0, 10, 2, 17, 3, by decide, by decide⟩
private theorem exists_394 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 394 :=
  ⟨0, 13, 12, 9, 0, by decide, by decide⟩
private theorem exists_395 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 395 :=
  ⟨0, 5, 3, 19, 1, by decide, by decide⟩
private theorem exists_396 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 396 :=
  ⟨0, 14, 10, 10, 2, by decide, by decide⟩
private theorem exists_397 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 397 :=
  ⟨1, 14, 10, 10, 2, by decide, by decide⟩
private theorem exists_398 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 398 :=
  ⟨0, 7, 5, 18, 1, by decide, by decide⟩
private theorem exists_399 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 399 :=
  ⟨1, 7, 5, 18, 1, by decide, by decide⟩
private theorem exists_400 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 400 :=
  ⟨0, 16, 12, 0, 2, by decide, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  interval_cases n
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311)
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331)
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351)
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371)
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391)
  exact exists_block_391_400 n hcut391 hhi

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a350021_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a350021_R1_H2_R1
