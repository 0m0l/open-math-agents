import OMAReductions.R_oeis_a059965_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 and 5 < n is a sum of three primes. The leftover is
  the same claim for every n > 400.
-/

namespace OMA.R_oeis_a059965_R1_H2_R1

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num

private theorem exists_251 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 251 := by
  refine ⟨3, 7, 241, prime_3, prime_7, prime_241, by decide⟩
private theorem exists_252 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 252 := by
  refine ⟨2, 11, 239, prime_2, prime_11, prime_239, by decide⟩
private theorem exists_253 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 253 := by
  refine ⟨3, 11, 239, prime_3, prime_11, prime_239, by decide⟩
private theorem exists_254 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 254 := by
  refine ⟨2, 11, 241, prime_2, prime_11, prime_241, by decide⟩
private theorem exists_255 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 255 := by
  refine ⟨2, 2, 251, prime_2, prime_2, prime_251, by decide⟩
private theorem exists_256 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 256 := by
  refine ⟨2, 3, 251, prime_2, prime_3, prime_251, by decide⟩
private theorem exists_257 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 257 := by
  refine ⟨3, 3, 251, prime_3, prime_3, prime_251, by decide⟩
private theorem exists_258 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 258 := by
  refine ⟨2, 5, 251, prime_2, prime_5, prime_251, by decide⟩
private theorem exists_259 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 259 := by
  refine ⟨3, 5, 251, prime_3, prime_5, prime_251, by decide⟩
private theorem exists_260 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 260 := by
  refine ⟨2, 7, 251, prime_2, prime_7, prime_251, by decide⟩
private theorem exists_261 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 261 := by
  refine ⟨2, 2, 257, prime_2, prime_2, prime_257, by decide⟩
private theorem exists_262 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 262 := by
  refine ⟨2, 3, 257, prime_2, prime_3, prime_257, by decide⟩
private theorem exists_263 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 263 := by
  refine ⟨3, 3, 257, prime_3, prime_3, prime_257, by decide⟩
private theorem exists_264 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 264 := by
  refine ⟨2, 5, 257, prime_2, prime_5, prime_257, by decide⟩
private theorem exists_265 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 265 := by
  refine ⟨3, 5, 257, prime_3, prime_5, prime_257, by decide⟩
private theorem exists_266 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 266 := by
  refine ⟨2, 7, 257, prime_2, prime_7, prime_257, by decide⟩
private theorem exists_267 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 267 := by
  refine ⟨2, 2, 263, prime_2, prime_2, prime_263, by decide⟩
private theorem exists_268 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 268 := by
  refine ⟨2, 3, 263, prime_2, prime_3, prime_263, by decide⟩
private theorem exists_269 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 269 := by
  refine ⟨3, 3, 263, prime_3, prime_3, prime_263, by decide⟩
private theorem exists_270 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 270 := by
  refine ⟨2, 5, 263, prime_2, prime_5, prime_263, by decide⟩
private theorem exists_271 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 271 := by
  refine ⟨3, 5, 263, prime_3, prime_5, prime_263, by decide⟩
private theorem exists_272 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 272 := by
  refine ⟨2, 7, 263, prime_2, prime_7, prime_263, by decide⟩
private theorem exists_273 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 273 := by
  refine ⟨2, 2, 269, prime_2, prime_2, prime_269, by decide⟩
private theorem exists_274 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 274 := by
  refine ⟨2, 3, 269, prime_2, prime_3, prime_269, by decide⟩
private theorem exists_275 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 275 := by
  refine ⟨2, 2, 271, prime_2, prime_2, prime_271, by decide⟩
private theorem exists_276 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 276 := by
  refine ⟨2, 3, 271, prime_2, prime_3, prime_271, by decide⟩
private theorem exists_277 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 277 := by
  refine ⟨3, 3, 271, prime_3, prime_3, prime_271, by decide⟩
private theorem exists_278 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 278 := by
  refine ⟨2, 5, 271, prime_2, prime_5, prime_271, by decide⟩
private theorem exists_279 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 279 := by
  refine ⟨3, 5, 271, prime_3, prime_5, prime_271, by decide⟩
private theorem exists_280 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 280 := by
  refine ⟨2, 7, 271, prime_2, prime_7, prime_271, by decide⟩
private theorem exists_281 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 281 := by
  refine ⟨2, 2, 277, prime_2, prime_2, prime_277, by decide⟩
private theorem exists_282 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 282 := by
  refine ⟨2, 3, 277, prime_2, prime_3, prime_277, by decide⟩
private theorem exists_283 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 283 := by
  refine ⟨3, 3, 277, prime_3, prime_3, prime_277, by decide⟩
private theorem exists_284 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 284 := by
  refine ⟨2, 5, 277, prime_2, prime_5, prime_277, by decide⟩
private theorem exists_285 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 285 := by
  refine ⟨2, 2, 281, prime_2, prime_2, prime_281, by decide⟩
private theorem exists_286 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 286 := by
  refine ⟨2, 3, 281, prime_2, prime_3, prime_281, by decide⟩
private theorem exists_287 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 287 := by
  refine ⟨2, 2, 283, prime_2, prime_2, prime_283, by decide⟩
private theorem exists_288 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 288 := by
  refine ⟨2, 3, 283, prime_2, prime_3, prime_283, by decide⟩
private theorem exists_289 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 289 := by
  refine ⟨3, 3, 283, prime_3, prime_3, prime_283, by decide⟩
private theorem exists_290 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 290 := by
  refine ⟨2, 5, 283, prime_2, prime_5, prime_283, by decide⟩
private theorem exists_291 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 291 := by
  refine ⟨3, 5, 283, prime_3, prime_5, prime_283, by decide⟩
private theorem exists_292 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 292 := by
  refine ⟨2, 7, 283, prime_2, prime_7, prime_283, by decide⟩
private theorem exists_293 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 293 := by
  refine ⟨3, 7, 283, prime_3, prime_7, prime_283, by decide⟩
private theorem exists_294 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 294 := by
  refine ⟨2, 11, 281, prime_2, prime_11, prime_281, by decide⟩
private theorem exists_295 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 295 := by
  refine ⟨3, 11, 281, prime_3, prime_11, prime_281, by decide⟩
private theorem exists_296 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 296 := by
  refine ⟨2, 11, 283, prime_2, prime_11, prime_283, by decide⟩
private theorem exists_297 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 297 := by
  refine ⟨2, 2, 293, prime_2, prime_2, prime_293, by decide⟩
private theorem exists_298 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 298 := by
  refine ⟨2, 3, 293, prime_2, prime_3, prime_293, by decide⟩
private theorem exists_299 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 299 := by
  refine ⟨3, 3, 293, prime_3, prime_3, prime_293, by decide⟩
private theorem exists_300 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 300 := by
  refine ⟨2, 5, 293, prime_2, prime_5, prime_293, by decide⟩
private theorem exists_301 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 301 := by
  refine ⟨3, 5, 293, prime_3, prime_5, prime_293, by decide⟩
private theorem exists_302 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 302 := by
  refine ⟨2, 7, 293, prime_2, prime_7, prime_293, by decide⟩
private theorem exists_303 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 303 := by
  refine ⟨3, 7, 293, prime_3, prime_7, prime_293, by decide⟩
private theorem exists_304 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 304 := by
  refine ⟨2, 19, 283, prime_2, prime_19, prime_283, by decide⟩
private theorem exists_305 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 305 := by
  refine ⟨3, 19, 283, prime_3, prime_19, prime_283, by decide⟩
private theorem exists_306 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 306 := by
  refine ⟨2, 11, 293, prime_2, prime_11, prime_293, by decide⟩
private theorem exists_307 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 307 := by
  refine ⟨3, 11, 293, prime_3, prime_11, prime_293, by decide⟩
private theorem exists_308 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 308 := by
  refine ⟨2, 13, 293, prime_2, prime_13, prime_293, by decide⟩
private theorem exists_309 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 309 := by
  refine ⟨3, 13, 293, prime_3, prime_13, prime_293, by decide⟩
private theorem exists_310 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 310 := by
  refine ⟨2, 31, 277, prime_2, prime_31, prime_277, by decide⟩
private theorem exists_311 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 311 := by
  refine ⟨2, 2, 307, prime_2, prime_2, prime_307, by decide⟩
private theorem exists_312 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 312 := by
  refine ⟨2, 3, 307, prime_2, prime_3, prime_307, by decide⟩
private theorem exists_313 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 313 := by
  refine ⟨3, 3, 307, prime_3, prime_3, prime_307, by decide⟩
private theorem exists_314 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 314 := by
  refine ⟨2, 5, 307, prime_2, prime_5, prime_307, by decide⟩
private theorem exists_315 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 315 := by
  refine ⟨2, 2, 311, prime_2, prime_2, prime_311, by decide⟩
private theorem exists_316 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 316 := by
  refine ⟨2, 3, 311, prime_2, prime_3, prime_311, by decide⟩
private theorem exists_317 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 317 := by
  refine ⟨2, 2, 313, prime_2, prime_2, prime_313, by decide⟩
private theorem exists_318 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 318 := by
  refine ⟨2, 3, 313, prime_2, prime_3, prime_313, by decide⟩
private theorem exists_319 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 319 := by
  refine ⟨3, 3, 313, prime_3, prime_3, prime_313, by decide⟩
private theorem exists_320 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 320 := by
  refine ⟨2, 5, 313, prime_2, prime_5, prime_313, by decide⟩
private theorem exists_321 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 321 := by
  refine ⟨2, 2, 317, prime_2, prime_2, prime_317, by decide⟩
private theorem exists_322 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 322 := by
  refine ⟨2, 3, 317, prime_2, prime_3, prime_317, by decide⟩
private theorem exists_323 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 323 := by
  refine ⟨3, 3, 317, prime_3, prime_3, prime_317, by decide⟩
private theorem exists_324 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 324 := by
  refine ⟨2, 5, 317, prime_2, prime_5, prime_317, by decide⟩
private theorem exists_325 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 325 := by
  refine ⟨3, 5, 317, prime_3, prime_5, prime_317, by decide⟩
private theorem exists_326 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 326 := by
  refine ⟨2, 7, 317, prime_2, prime_7, prime_317, by decide⟩
private theorem exists_327 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 327 := by
  refine ⟨3, 7, 317, prime_3, prime_7, prime_317, by decide⟩
private theorem exists_328 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 328 := by
  refine ⟨2, 13, 313, prime_2, prime_13, prime_313, by decide⟩
private theorem exists_329 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 329 := by
  refine ⟨3, 13, 313, prime_3, prime_13, prime_313, by decide⟩
private theorem exists_330 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 330 := by
  refine ⟨2, 11, 317, prime_2, prime_11, prime_317, by decide⟩
private theorem exists_331 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 331 := by
  refine ⟨3, 11, 317, prime_3, prime_11, prime_317, by decide⟩
private theorem exists_332 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 332 := by
  refine ⟨2, 13, 317, prime_2, prime_13, prime_317, by decide⟩
private theorem exists_333 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 333 := by
  refine ⟨3, 13, 317, prime_3, prime_13, prime_317, by decide⟩
private theorem exists_334 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 334 := by
  refine ⟨2, 19, 313, prime_2, prime_19, prime_313, by decide⟩
private theorem exists_335 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 335 := by
  refine ⟨2, 2, 331, prime_2, prime_2, prime_331, by decide⟩
private theorem exists_336 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 336 := by
  refine ⟨2, 3, 331, prime_2, prime_3, prime_331, by decide⟩
private theorem exists_337 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 337 := by
  refine ⟨3, 3, 331, prime_3, prime_3, prime_331, by decide⟩
private theorem exists_338 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 338 := by
  refine ⟨2, 5, 331, prime_2, prime_5, prime_331, by decide⟩
private theorem exists_339 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 339 := by
  refine ⟨3, 5, 331, prime_3, prime_5, prime_331, by decide⟩
private theorem exists_340 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 340 := by
  refine ⟨2, 7, 331, prime_2, prime_7, prime_331, by decide⟩
private theorem exists_341 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 341 := by
  refine ⟨2, 2, 337, prime_2, prime_2, prime_337, by decide⟩
private theorem exists_342 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 342 := by
  refine ⟨2, 3, 337, prime_2, prime_3, prime_337, by decide⟩
private theorem exists_343 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 343 := by
  refine ⟨3, 3, 337, prime_3, prime_3, prime_337, by decide⟩
private theorem exists_344 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 344 := by
  refine ⟨2, 5, 337, prime_2, prime_5, prime_337, by decide⟩
private theorem exists_345 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 345 := by
  refine ⟨3, 5, 337, prime_3, prime_5, prime_337, by decide⟩
private theorem exists_346 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 346 := by
  refine ⟨2, 7, 337, prime_2, prime_7, prime_337, by decide⟩
private theorem exists_347 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 347 := by
  refine ⟨3, 7, 337, prime_3, prime_7, prime_337, by decide⟩
private theorem exists_348 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 348 := by
  refine ⟨2, 29, 317, prime_2, prime_29, prime_317, by decide⟩
private theorem exists_349 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 349 := by
  refine ⟨3, 29, 317, prime_3, prime_29, prime_317, by decide⟩
private theorem exists_350 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 350 := by
  refine ⟨2, 11, 337, prime_2, prime_11, prime_337, by decide⟩
private theorem exists_351 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 351 := by
  refine ⟨2, 2, 347, prime_2, prime_2, prime_347, by decide⟩
private theorem exists_352 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 352 := by
  refine ⟨2, 3, 347, prime_2, prime_3, prime_347, by decide⟩
private theorem exists_353 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 353 := by
  refine ⟨2, 2, 349, prime_2, prime_2, prime_349, by decide⟩
private theorem exists_354 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 354 := by
  refine ⟨2, 3, 349, prime_2, prime_3, prime_349, by decide⟩
private theorem exists_355 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 355 := by
  refine ⟨3, 3, 349, prime_3, prime_3, prime_349, by decide⟩
private theorem exists_356 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 356 := by
  refine ⟨2, 5, 349, prime_2, prime_5, prime_349, by decide⟩
private theorem exists_357 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 357 := by
  refine ⟨2, 2, 353, prime_2, prime_2, prime_353, by decide⟩
private theorem exists_358 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 358 := by
  refine ⟨2, 3, 353, prime_2, prime_3, prime_353, by decide⟩
private theorem exists_359 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 359 := by
  refine ⟨3, 3, 353, prime_3, prime_3, prime_353, by decide⟩
private theorem exists_360 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 360 := by
  refine ⟨2, 5, 353, prime_2, prime_5, prime_353, by decide⟩
private theorem exists_361 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 361 := by
  refine ⟨3, 5, 353, prime_3, prime_5, prime_353, by decide⟩
private theorem exists_362 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 362 := by
  refine ⟨2, 7, 353, prime_2, prime_7, prime_353, by decide⟩
private theorem exists_363 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 363 := by
  refine ⟨2, 2, 359, prime_2, prime_2, prime_359, by decide⟩
private theorem exists_364 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 364 := by
  refine ⟨2, 3, 359, prime_2, prime_3, prime_359, by decide⟩
private theorem exists_365 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 365 := by
  refine ⟨3, 3, 359, prime_3, prime_3, prime_359, by decide⟩
private theorem exists_366 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 366 := by
  refine ⟨2, 5, 359, prime_2, prime_5, prime_359, by decide⟩
private theorem exists_367 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 367 := by
  refine ⟨3, 5, 359, prime_3, prime_5, prime_359, by decide⟩
private theorem exists_368 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 368 := by
  refine ⟨2, 7, 359, prime_2, prime_7, prime_359, by decide⟩
private theorem exists_369 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 369 := by
  refine ⟨3, 7, 359, prime_3, prime_7, prime_359, by decide⟩
private theorem exists_370 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 370 := by
  refine ⟨2, 19, 349, prime_2, prime_19, prime_349, by decide⟩
private theorem exists_371 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 371 := by
  refine ⟨2, 2, 367, prime_2, prime_2, prime_367, by decide⟩
private theorem exists_372 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 372 := by
  refine ⟨2, 3, 367, prime_2, prime_3, prime_367, by decide⟩
private theorem exists_373 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 373 := by
  refine ⟨3, 3, 367, prime_3, prime_3, prime_367, by decide⟩
private theorem exists_374 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 374 := by
  refine ⟨2, 5, 367, prime_2, prime_5, prime_367, by decide⟩
private theorem exists_375 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 375 := by
  refine ⟨3, 5, 367, prime_3, prime_5, prime_367, by decide⟩
private theorem exists_376 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 376 := by
  refine ⟨2, 7, 367, prime_2, prime_7, prime_367, by decide⟩
private theorem exists_377 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 377 := by
  refine ⟨2, 2, 373, prime_2, prime_2, prime_373, by decide⟩
private theorem exists_378 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 378 := by
  refine ⟨2, 3, 373, prime_2, prime_3, prime_373, by decide⟩
private theorem exists_379 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 379 := by
  refine ⟨3, 3, 373, prime_3, prime_3, prime_373, by decide⟩
private theorem exists_380 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 380 := by
  refine ⟨2, 5, 373, prime_2, prime_5, prime_373, by decide⟩
private theorem exists_381 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 381 := by
  refine ⟨3, 5, 373, prime_3, prime_5, prime_373, by decide⟩
private theorem exists_382 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 382 := by
  refine ⟨2, 7, 373, prime_2, prime_7, prime_373, by decide⟩
private theorem exists_383 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 383 := by
  refine ⟨2, 2, 379, prime_2, prime_2, prime_379, by decide⟩
private theorem exists_384 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 384 := by
  refine ⟨2, 3, 379, prime_2, prime_3, prime_379, by decide⟩
private theorem exists_385 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 385 := by
  refine ⟨3, 3, 379, prime_3, prime_3, prime_379, by decide⟩
private theorem exists_386 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 386 := by
  refine ⟨2, 5, 379, prime_2, prime_5, prime_379, by decide⟩
private theorem exists_387 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 387 := by
  refine ⟨2, 2, 383, prime_2, prime_2, prime_383, by decide⟩
private theorem exists_388 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 388 := by
  refine ⟨2, 3, 383, prime_2, prime_3, prime_383, by decide⟩
private theorem exists_389 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 389 := by
  refine ⟨3, 3, 383, prime_3, prime_3, prime_383, by decide⟩
private theorem exists_390 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 390 := by
  refine ⟨2, 5, 383, prime_2, prime_5, prime_383, by decide⟩
private theorem exists_391 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 391 := by
  refine ⟨3, 5, 383, prime_3, prime_5, prime_383, by decide⟩
private theorem exists_392 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 392 := by
  refine ⟨2, 7, 383, prime_2, prime_7, prime_383, by decide⟩
private theorem exists_393 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 393 := by
  refine ⟨2, 2, 389, prime_2, prime_2, prime_389, by decide⟩
private theorem exists_394 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 394 := by
  refine ⟨2, 3, 389, prime_2, prime_3, prime_389, by decide⟩
private theorem exists_395 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 395 := by
  refine ⟨3, 3, 389, prime_3, prime_3, prime_389, by decide⟩
private theorem exists_396 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 396 := by
  refine ⟨2, 5, 389, prime_2, prime_5, prime_389, by decide⟩
private theorem exists_397 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 397 := by
  refine ⟨3, 5, 389, prime_3, prime_5, prime_389, by decide⟩
private theorem exists_398 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 398 := by
  refine ⟨2, 7, 389, prime_2, prime_7, prime_389, by decide⟩
private theorem exists_399 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 399 := by
  refine ⟨3, 7, 389, prime_3, prime_7, prime_389, by decide⟩
private theorem exists_400 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 400 := by
  refine ⟨2, 19, 379, prime_2, prime_19, prime_379, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) (h5 : 5 < n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271) h5
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291) h5
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311) h5
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331) h5
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351) h5
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371) h5
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391) h5
  exact exists_block_391_400 n hcut391 hhi h5

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 5 < n → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN h5
  exact exists_of_range n hn hN h5

theorem main : H1 → H2 → OMA.R_oeis_a059965_R1.H2 := by
  intro h1 h2 n hn h5
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h h5

end OMA.R_oeis_a059965_R1_H2_R1

