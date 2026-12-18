import OMAReductions.R_oeis_a303234_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of two terms of the form x(x+1)/2 + 2^y.
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a303234_R1_H2_R1

open OMA.S_oeis_a303234

private theorem exists_301 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 301 := by
  refine ⟨2, 299, ⟨1, 0, by decide⟩, ⟨18, 7, by decide⟩, by decide⟩
private theorem exists_302 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 302 := by
  refine ⟨1, 301, ⟨0, 0, by decide⟩, ⟨24, 0, by decide⟩, by decide⟩
private theorem exists_303 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 303 := by
  refine ⟨1, 302, ⟨0, 0, by decide⟩, ⟨24, 1, by decide⟩, by decide⟩
private theorem exists_304 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 304 := by
  refine ⟨2, 302, ⟨1, 0, by decide⟩, ⟨24, 1, by decide⟩, by decide⟩
private theorem exists_305 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 305 := by
  refine ⟨1, 304, ⟨0, 0, by decide⟩, ⟨24, 2, by decide⟩, by decide⟩
private theorem exists_306 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 306 := by
  refine ⟨2, 304, ⟨1, 0, by decide⟩, ⟨24, 2, by decide⟩, by decide⟩
private theorem exists_307 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 307 := by
  refine ⟨3, 304, ⟨1, 1, by decide⟩, ⟨24, 2, by decide⟩, by decide⟩
private theorem exists_308 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 308 := by
  refine ⟨4, 304, ⟨2, 0, by decide⟩, ⟨24, 2, by decide⟩, by decide⟩
private theorem exists_309 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 309 := by
  refine ⟨1, 308, ⟨0, 0, by decide⟩, ⟨24, 3, by decide⟩, by decide⟩
private theorem exists_310 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 310 := by
  refine ⟨2, 308, ⟨1, 0, by decide⟩, ⟨24, 3, by decide⟩, by decide⟩
private theorem exists_311 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 311 := by
  refine ⟨3, 308, ⟨1, 1, by decide⟩, ⟨24, 3, by decide⟩, by decide⟩
private theorem exists_312 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 312 := by
  refine ⟨1, 311, ⟨0, 0, by decide⟩, ⟨10, 8, by decide⟩, by decide⟩
private theorem exists_313 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 313 := by
  refine ⟨2, 311, ⟨1, 0, by decide⟩, ⟨10, 8, by decide⟩, by decide⟩
private theorem exists_314 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 314 := by
  refine ⟨3, 311, ⟨1, 1, by decide⟩, ⟨10, 8, by decide⟩, by decide⟩
private theorem exists_315 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 315 := by
  refine ⟨4, 311, ⟨2, 0, by decide⟩, ⟨10, 8, by decide⟩, by decide⟩
private theorem exists_316 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 316 := by
  refine ⟨5, 311, ⟨2, 1, by decide⟩, ⟨10, 8, by decide⟩, by decide⟩
private theorem exists_317 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 317 := by
  refine ⟨1, 316, ⟨0, 0, by decide⟩, ⟨24, 4, by decide⟩, by decide⟩
private theorem exists_318 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 318 := by
  refine ⟨1, 317, ⟨0, 0, by decide⟩, ⟨22, 6, by decide⟩, by decide⟩
private theorem exists_319 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 319 := by
  refine ⟨1, 318, ⟨0, 0, by decide⟩, ⟨19, 7, by decide⟩, by decide⟩
private theorem exists_320 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 320 := by
  refine ⟨2, 318, ⟨1, 0, by decide⟩, ⟨19, 7, by decide⟩, by decide⟩
private theorem exists_321 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 321 := by
  refine ⟨3, 318, ⟨1, 1, by decide⟩, ⟨19, 7, by decide⟩, by decide⟩
private theorem exists_322 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 322 := by
  refine ⟨4, 318, ⟨2, 0, by decide⟩, ⟨19, 7, by decide⟩, by decide⟩
private theorem exists_323 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 323 := by
  refine ⟨1, 322, ⟨0, 0, by decide⟩, ⟨11, 8, by decide⟩, by decide⟩
private theorem exists_324 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 324 := by
  refine ⟨2, 322, ⟨1, 0, by decide⟩, ⟨11, 8, by decide⟩, by decide⟩
private theorem exists_325 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 325 := by
  refine ⟨3, 322, ⟨1, 1, by decide⟩, ⟨11, 8, by decide⟩, by decide⟩
private theorem exists_326 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 326 := by
  refine ⟨4, 322, ⟨2, 0, by decide⟩, ⟨11, 8, by decide⟩, by decide⟩
private theorem exists_327 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 327 := by
  refine ⟨1, 326, ⟨0, 0, by decide⟩, ⟨25, 0, by decide⟩, by decide⟩
private theorem exists_328 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 328 := by
  refine ⟨1, 327, ⟨0, 0, by decide⟩, ⟨25, 1, by decide⟩, by decide⟩
private theorem exists_329 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 329 := by
  refine ⟨2, 327, ⟨1, 0, by decide⟩, ⟨25, 1, by decide⟩, by decide⟩
private theorem exists_330 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 330 := by
  refine ⟨1, 329, ⟨0, 0, by decide⟩, ⟨25, 2, by decide⟩, by decide⟩
private theorem exists_331 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 331 := by
  refine ⟨2, 329, ⟨1, 0, by decide⟩, ⟨25, 2, by decide⟩, by decide⟩
private theorem exists_332 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 332 := by
  refine ⟨3, 329, ⟨1, 1, by decide⟩, ⟨25, 2, by decide⟩, by decide⟩
private theorem exists_333 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 333 := by
  refine ⟨1, 332, ⟨0, 0, by decide⟩, ⟨24, 5, by decide⟩, by decide⟩
private theorem exists_334 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 334 := by
  refine ⟨1, 333, ⟨0, 0, by decide⟩, ⟨25, 3, by decide⟩, by decide⟩
private theorem exists_335 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 335 := by
  refine ⟨1, 334, ⟨0, 0, by decide⟩, ⟨12, 8, by decide⟩, by decide⟩
private theorem exists_336 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 336 := by
  refine ⟨2, 334, ⟨1, 0, by decide⟩, ⟨12, 8, by decide⟩, by decide⟩
private theorem exists_337 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 337 := by
  refine ⟨3, 334, ⟨1, 1, by decide⟩, ⟨12, 8, by decide⟩, by decide⟩
private theorem exists_338 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 338 := by
  refine ⟨4, 334, ⟨2, 0, by decide⟩, ⟨12, 8, by decide⟩, by decide⟩
private theorem exists_339 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 339 := by
  refine ⟨1, 338, ⟨0, 0, by decide⟩, ⟨20, 7, by decide⟩, by decide⟩
private theorem exists_340 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 340 := by
  refine ⟨2, 338, ⟨1, 0, by decide⟩, ⟨20, 7, by decide⟩, by decide⟩
private theorem exists_341 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 341 := by
  refine ⟨1, 340, ⟨0, 0, by decide⟩, ⟨23, 6, by decide⟩, by decide⟩
private theorem exists_342 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 342 := by
  refine ⟨1, 341, ⟨0, 0, by decide⟩, ⟨25, 4, by decide⟩, by decide⟩
private theorem exists_343 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 343 := by
  refine ⟨2, 341, ⟨1, 0, by decide⟩, ⟨25, 4, by decide⟩, by decide⟩
private theorem exists_344 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 344 := by
  refine ⟨3, 341, ⟨1, 1, by decide⟩, ⟨25, 4, by decide⟩, by decide⟩
private theorem exists_345 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 345 := by
  refine ⟨4, 341, ⟨2, 0, by decide⟩, ⟨25, 4, by decide⟩, by decide⟩
private theorem exists_346 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 346 := by
  refine ⟨5, 341, ⟨2, 1, by decide⟩, ⟨25, 4, by decide⟩, by decide⟩
private theorem exists_347 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 347 := by
  refine ⟨7, 340, ⟨3, 0, by decide⟩, ⟨23, 6, by decide⟩, by decide⟩
private theorem exists_348 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 348 := by
  refine ⟨1, 347, ⟨0, 0, by decide⟩, ⟨13, 8, by decide⟩, by decide⟩
private theorem exists_349 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 349 := by
  refine ⟨2, 347, ⟨1, 0, by decide⟩, ⟨13, 8, by decide⟩, by decide⟩
private theorem exists_350 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 350 := by
  refine ⟨3, 347, ⟨1, 1, by decide⟩, ⟨13, 8, by decide⟩, by decide⟩
private theorem exists_351 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 351 := by
  refine ⟨4, 347, ⟨2, 0, by decide⟩, ⟨13, 8, by decide⟩, by decide⟩
private theorem exists_352 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 352 := by
  refine ⟨5, 347, ⟨2, 1, by decide⟩, ⟨13, 8, by decide⟩, by decide⟩
private theorem exists_353 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 353 := by
  refine ⟨1, 352, ⟨0, 0, by decide⟩, ⟨26, 0, by decide⟩, by decide⟩
private theorem exists_354 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 354 := by
  refine ⟨1, 353, ⟨0, 0, by decide⟩, ⟨26, 1, by decide⟩, by decide⟩
private theorem exists_355 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 355 := by
  refine ⟨2, 353, ⟨1, 0, by decide⟩, ⟨26, 1, by decide⟩, by decide⟩
private theorem exists_356 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 356 := by
  refine ⟨1, 355, ⟨0, 0, by decide⟩, ⟨26, 2, by decide⟩, by decide⟩
private theorem exists_357 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 357 := by
  refine ⟨2, 355, ⟨1, 0, by decide⟩, ⟨26, 2, by decide⟩, by decide⟩
private theorem exists_358 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 358 := by
  refine ⟨1, 357, ⟨0, 0, by decide⟩, ⟨25, 5, by decide⟩, by decide⟩
private theorem exists_359 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 359 := by
  refine ⟨2, 357, ⟨1, 0, by decide⟩, ⟨25, 5, by decide⟩, by decide⟩
private theorem exists_360 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 360 := by
  refine ⟨1, 359, ⟨0, 0, by decide⟩, ⟨26, 3, by decide⟩, by decide⟩
private theorem exists_361 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 361 := by
  refine ⟨2, 359, ⟨1, 0, by decide⟩, ⟨26, 3, by decide⟩, by decide⟩
private theorem exists_362 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 362 := by
  refine ⟨1, 361, ⟨0, 0, by decide⟩, ⟨14, 8, by decide⟩, by decide⟩
private theorem exists_363 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 363 := by
  refine ⟨2, 361, ⟨1, 0, by decide⟩, ⟨14, 8, by decide⟩, by decide⟩
private theorem exists_364 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 364 := by
  refine ⟨3, 361, ⟨1, 1, by decide⟩, ⟨14, 8, by decide⟩, by decide⟩
private theorem exists_365 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 365 := by
  refine ⟨1, 364, ⟨0, 0, by decide⟩, ⟨24, 6, by decide⟩, by decide⟩
private theorem exists_366 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 366 := by
  refine ⟨2, 364, ⟨1, 0, by decide⟩, ⟨24, 6, by decide⟩, by decide⟩
private theorem exists_367 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 367 := by
  refine ⟨3, 364, ⟨1, 1, by decide⟩, ⟨24, 6, by decide⟩, by decide⟩
private theorem exists_368 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 368 := by
  refine ⟨1, 367, ⟨0, 0, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_369 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 369 := by
  refine ⟨2, 367, ⟨1, 0, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_370 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 370 := by
  refine ⟨3, 367, ⟨1, 1, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_371 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 371 := by
  refine ⟨4, 367, ⟨2, 0, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_372 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 372 := by
  refine ⟨5, 367, ⟨2, 1, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_373 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 373 := by
  refine ⟨9, 364, ⟨1, 3, by decide⟩, ⟨24, 6, by decide⟩, by decide⟩
private theorem exists_374 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 374 := by
  refine ⟨7, 367, ⟨3, 0, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_375 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 375 := by
  refine ⟨8, 367, ⟨3, 1, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_376 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 376 := by
  refine ⟨9, 367, ⟨1, 3, by decide⟩, ⟨26, 4, by decide⟩, by decide⟩
private theorem exists_377 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 377 := by
  refine ⟨1, 376, ⟨0, 0, by decide⟩, ⟨15, 8, by decide⟩, by decide⟩
private theorem exists_378 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 378 := by
  refine ⟨2, 376, ⟨1, 0, by decide⟩, ⟨15, 8, by decide⟩, by decide⟩
private theorem exists_379 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 379 := by
  refine ⟨3, 376, ⟨1, 1, by decide⟩, ⟨15, 8, by decide⟩, by decide⟩
private theorem exists_380 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 380 := by
  refine ⟨1, 379, ⟨0, 0, by decide⟩, ⟨27, 0, by decide⟩, by decide⟩
private theorem exists_381 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 381 := by
  refine ⟨1, 380, ⟨0, 0, by decide⟩, ⟨27, 1, by decide⟩, by decide⟩
private theorem exists_382 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 382 := by
  refine ⟨1, 381, ⟨0, 0, by decide⟩, ⟨22, 7, by decide⟩, by decide⟩
private theorem exists_383 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 383 := by
  refine ⟨1, 382, ⟨0, 0, by decide⟩, ⟨27, 2, by decide⟩, by decide⟩
private theorem exists_384 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 384 := by
  refine ⟨1, 383, ⟨0, 0, by decide⟩, ⟨26, 5, by decide⟩, by decide⟩
private theorem exists_385 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 385 := by
  refine ⟨2, 383, ⟨1, 0, by decide⟩, ⟨26, 5, by decide⟩, by decide⟩
private theorem exists_386 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 386 := by
  refine ⟨3, 383, ⟨1, 1, by decide⟩, ⟨26, 5, by decide⟩, by decide⟩
private theorem exists_387 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 387 := by
  refine ⟨1, 386, ⟨0, 0, by decide⟩, ⟨27, 3, by decide⟩, by decide⟩
private theorem exists_388 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 388 := by
  refine ⟨2, 386, ⟨1, 0, by decide⟩, ⟨27, 3, by decide⟩, by decide⟩
private theorem exists_389 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 389 := by
  refine ⟨3, 386, ⟨1, 1, by decide⟩, ⟨27, 3, by decide⟩, by decide⟩
private theorem exists_390 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 390 := by
  refine ⟨1, 389, ⟨0, 0, by decide⟩, ⟨25, 6, by decide⟩, by decide⟩
private theorem exists_391 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 391 := by
  refine ⟨2, 389, ⟨1, 0, by decide⟩, ⟨25, 6, by decide⟩, by decide⟩
private theorem exists_392 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 392 := by
  refine ⟨3, 389, ⟨1, 1, by decide⟩, ⟨25, 6, by decide⟩, by decide⟩
private theorem exists_393 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 393 := by
  refine ⟨1, 392, ⟨0, 0, by decide⟩, ⟨16, 8, by decide⟩, by decide⟩
private theorem exists_394 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 394 := by
  refine ⟨2, 392, ⟨1, 0, by decide⟩, ⟨16, 8, by decide⟩, by decide⟩
private theorem exists_395 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 395 := by
  refine ⟨1, 394, ⟨0, 0, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_396 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 396 := by
  refine ⟨2, 394, ⟨1, 0, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_397 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 397 := by
  refine ⟨3, 394, ⟨1, 1, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_398 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 398 := by
  refine ⟨4, 394, ⟨2, 0, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_399 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 399 := by
  refine ⟨5, 394, ⟨2, 1, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_400 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 400 := by
  refine ⟨8, 392, ⟨3, 1, by decide⟩, ⟨16, 8, by decide⟩, by decide⟩
private theorem exists_401 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 401 := by
  refine ⟨7, 394, ⟨3, 0, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_402 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 402 := by
  refine ⟨8, 394, ⟨3, 1, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_403 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 403 := by
  refine ⟨9, 394, ⟨1, 3, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_404 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 404 := by
  refine ⟨10, 394, ⟨3, 2, by decide⟩, ⟨27, 4, by decide⟩, by decide⟩
private theorem exists_405 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 405 := by
  refine ⟨1, 404, ⟨0, 0, by decide⟩, ⟨23, 7, by decide⟩, by decide⟩
private theorem exists_406 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 406 := by
  refine ⟨2, 404, ⟨1, 0, by decide⟩, ⟨23, 7, by decide⟩, by decide⟩
private theorem exists_407 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 407 := by
  refine ⟨3, 404, ⟨1, 1, by decide⟩, ⟨23, 7, by decide⟩, by decide⟩
private theorem exists_408 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 408 := by
  refine ⟨1, 407, ⟨0, 0, by decide⟩, ⟨28, 0, by decide⟩, by decide⟩
private theorem exists_409 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 409 := by
  refine ⟨1, 408, ⟨0, 0, by decide⟩, ⟨28, 1, by decide⟩, by decide⟩
private theorem exists_410 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 410 := by
  refine ⟨1, 409, ⟨0, 0, by decide⟩, ⟨17, 8, by decide⟩, by decide⟩
private theorem exists_411 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 411 := by
  refine ⟨1, 410, ⟨0, 0, by decide⟩, ⟨28, 2, by decide⟩, by decide⟩
private theorem exists_412 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 412 := by
  refine ⟨2, 410, ⟨1, 0, by decide⟩, ⟨28, 2, by decide⟩, by decide⟩
private theorem exists_413 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 413 := by
  refine ⟨3, 410, ⟨1, 1, by decide⟩, ⟨28, 2, by decide⟩, by decide⟩
private theorem exists_414 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 414 := by
  refine ⟨4, 410, ⟨2, 0, by decide⟩, ⟨28, 2, by decide⟩, by decide⟩
private theorem exists_415 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 415 := by
  refine ⟨1, 414, ⟨0, 0, by decide⟩, ⟨28, 3, by decide⟩, by decide⟩
private theorem exists_416 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 416 := by
  refine ⟨1, 415, ⟨0, 0, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_417 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 417 := by
  refine ⟨2, 415, ⟨1, 0, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_418 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 418 := by
  refine ⟨3, 415, ⟨1, 1, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_419 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 419 := by
  refine ⟨4, 415, ⟨2, 0, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_420 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 420 := by
  refine ⟨5, 415, ⟨2, 1, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_421 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 421 := by
  refine ⟨7, 414, ⟨3, 0, by decide⟩, ⟨28, 3, by decide⟩, by decide⟩
private theorem exists_422 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 422 := by
  refine ⟨7, 415, ⟨3, 0, by decide⟩, ⟨26, 6, by decide⟩, by decide⟩
private theorem exists_423 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 423 := by
  refine ⟨1, 422, ⟨0, 0, by decide⟩, ⟨28, 4, by decide⟩, by decide⟩
private theorem exists_424 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 424 := by
  refine ⟨2, 422, ⟨1, 0, by decide⟩, ⟨28, 4, by decide⟩, by decide⟩
private theorem exists_425 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 425 := by
  refine ⟨3, 422, ⟨1, 1, by decide⟩, ⟨28, 4, by decide⟩, by decide⟩
private theorem exists_426 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 426 := by
  refine ⟨4, 422, ⟨2, 0, by decide⟩, ⟨28, 4, by decide⟩, by decide⟩
private theorem exists_427 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 427 := by
  refine ⟨5, 422, ⟨2, 1, by decide⟩, ⟨28, 4, by decide⟩, by decide⟩
private theorem exists_428 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 428 := by
  refine ⟨1, 427, ⟨0, 0, by decide⟩, ⟨18, 8, by decide⟩, by decide⟩
private theorem exists_429 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 429 := by
  refine ⟨1, 428, ⟨0, 0, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_430 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 430 := by
  refine ⟨2, 428, ⟨1, 0, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_431 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 431 := by
  refine ⟨3, 428, ⟨1, 1, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_432 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 432 := by
  refine ⟨4, 428, ⟨2, 0, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_433 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 433 := by
  refine ⟨5, 428, ⟨2, 1, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_434 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 434 := by
  refine ⟨7, 427, ⟨3, 0, by decide⟩, ⟨18, 8, by decide⟩, by decide⟩
private theorem exists_435 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 435 := by
  refine ⟨7, 428, ⟨3, 0, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_436 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 436 := by
  refine ⟨8, 428, ⟨3, 1, by decide⟩, ⟨24, 7, by decide⟩, by decide⟩
private theorem exists_437 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 437 := by
  refine ⟨1, 436, ⟨0, 0, by decide⟩, ⟨29, 0, by decide⟩, by decide⟩
private theorem exists_438 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 438 := by
  refine ⟨1, 437, ⟨0, 0, by decide⟩, ⟨29, 1, by decide⟩, by decide⟩
private theorem exists_439 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 439 := by
  refine ⟨1, 438, ⟨0, 0, by decide⟩, ⟨28, 5, by decide⟩, by decide⟩
private theorem exists_440 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 440 := by
  refine ⟨1, 439, ⟨0, 0, by decide⟩, ⟨29, 2, by decide⟩, by decide⟩
private theorem exists_441 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 441 := by
  refine ⟨2, 439, ⟨1, 0, by decide⟩, ⟨29, 2, by decide⟩, by decide⟩
private theorem exists_442 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 442 := by
  refine ⟨3, 439, ⟨1, 1, by decide⟩, ⟨29, 2, by decide⟩, by decide⟩
private theorem exists_443 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 443 := by
  refine ⟨1, 442, ⟨0, 0, by decide⟩, ⟨27, 6, by decide⟩, by decide⟩
private theorem exists_444 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 444 := by
  refine ⟨1, 443, ⟨0, 0, by decide⟩, ⟨29, 3, by decide⟩, by decide⟩
private theorem exists_445 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 445 := by
  refine ⟨2, 443, ⟨1, 0, by decide⟩, ⟨29, 3, by decide⟩, by decide⟩
private theorem exists_446 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 446 := by
  refine ⟨3, 443, ⟨1, 1, by decide⟩, ⟨29, 3, by decide⟩, by decide⟩
private theorem exists_447 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 447 := by
  refine ⟨1, 446, ⟨0, 0, by decide⟩, ⟨19, 8, by decide⟩, by decide⟩
private theorem exists_448 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 448 := by
  refine ⟨2, 446, ⟨1, 0, by decide⟩, ⟨19, 8, by decide⟩, by decide⟩
private theorem exists_449 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 449 := by
  refine ⟨3, 446, ⟨1, 1, by decide⟩, ⟨19, 8, by decide⟩, by decide⟩
private theorem exists_450 :
    ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = 450 := by
  refine ⟨4, 446, ⟨2, 0, by decide⟩, ⟨19, 8, by decide⟩, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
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
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ s t : ℕ, OMA.S_oeis_a303234.IsTerm s ∧ OMA.S_oeis_a303234.IsTerm t ∧ s + t = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ s t : ℕ, IsTerm s ∧ IsTerm t ∧ s + t = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303234_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a303234_R1_H2_R1

