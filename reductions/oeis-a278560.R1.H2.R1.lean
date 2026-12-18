import OMAReductions.R_oeis_a278560_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a square plus a term m = x^2+y^2+z^2 with x+3y+5z a
  square. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a278560_R1_H2_R1

open OMA.S_oeis_a278560

private theorem exists_301 :
    ∃ w m : ℕ, IsTerm m ∧ 301 = w ^ 2 + m := by
  refine ⟨0, 301, ⟨3, 16, 6, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_302 :
    ∃ w m : ℕ, IsTerm m ∧ 302 = w ^ 2 + m := by
  refine ⟨0, 302, ⟨3, 17, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_303 :
    ∃ w m : ℕ, IsTerm m ∧ 303 = w ^ 2 + m := by
  refine ⟨1, 302, ⟨3, 17, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_304 :
    ∃ w m : ℕ, IsTerm m ∧ 304 = w ^ 2 + m := by
  refine ⟨0, 304, ⟨4, 12, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_305 :
    ∃ w m : ℕ, IsTerm m ∧ 305 = w ^ 2 + m := by
  refine ⟨0, 305, ⟨13, 6, 10, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_306 :
    ∃ w m : ℕ, IsTerm m ∧ 306 = w ^ 2 + m := by
  refine ⟨0, 306, ⟨5, 5, 16, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_307 :
    ∃ w m : ℕ, IsTerm m ∧ 307 = w ^ 2 + m := by
  refine ⟨1, 306, ⟨5, 5, 16, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_308 :
    ∃ w m : ℕ, IsTerm m ∧ 308 = w ^ 2 + m := by
  refine ⟨2, 304, ⟨4, 12, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_309 :
    ∃ w m : ℕ, IsTerm m ∧ 309 = w ^ 2 + m := by
  refine ⟨2, 305, ⟨13, 6, 10, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_310 :
    ∃ w m : ℕ, IsTerm m ∧ 310 = w ^ 2 + m := by
  refine ⟨0, 310, ⟨7, 6, 15, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_311 :
    ∃ w m : ℕ, IsTerm m ∧ 311 = w ^ 2 + m := by
  refine ⟨1, 310, ⟨7, 6, 15, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_312 :
    ∃ w m : ℕ, IsTerm m ∧ 312 = w ^ 2 + m := by
  refine ⟨0, 312, ⟨14, 10, 4, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_313 :
    ∃ w m : ℕ, IsTerm m ∧ 313 = w ^ 2 + m := by
  refine ⟨0, 313, ⟨9, 14, 6, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_314 :
    ∃ w m : ℕ, IsTerm m ∧ 314 = w ^ 2 + m := by
  refine ⟨0, 314, ⟨0, 5, 17, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_315 :
    ∃ w m : ℕ, IsTerm m ∧ 315 = w ^ 2 + m := by
  refine ⟨1, 314, ⟨0, 5, 17, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_316 :
    ∃ w m : ℕ, IsTerm m ∧ 316 = w ^ 2 + m := by
  refine ⟨2, 312, ⟨14, 10, 4, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_317 :
    ∃ w m : ℕ, IsTerm m ∧ 317 = w ^ 2 + m := by
  refine ⟨0, 317, ⟨11, 0, 14, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_318 :
    ∃ w m : ℕ, IsTerm m ∧ 318 = w ^ 2 + m := by
  refine ⟨1, 317, ⟨11, 0, 14, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_319 :
    ∃ w m : ℕ, IsTerm m ∧ 319 = w ^ 2 + m := by
  refine ⟨3, 310, ⟨7, 6, 15, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_320 :
    ∃ w m : ℕ, IsTerm m ∧ 320 = w ^ 2 + m := by
  refine ⟨4, 304, ⟨4, 12, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_321 :
    ∃ w m : ℕ, IsTerm m ∧ 321 = w ^ 2 + m := by
  refine ⟨0, 321, ⟨17, 4, 4, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_322 :
    ∃ w m : ℕ, IsTerm m ∧ 322 = w ^ 2 + m := by
  refine ⟨0, 322, ⟨13, 12, 3, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_323 :
    ∃ w m : ℕ, IsTerm m ∧ 323 = w ^ 2 + m := by
  refine ⟨1, 322, ⟨13, 12, 3, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_324 :
    ∃ w m : ℕ, IsTerm m ∧ 324 = w ^ 2 + m := by
  refine ⟨7, 275, ⟨1, 15, 7, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_325 :
    ∃ w m : ℕ, IsTerm m ∧ 325 = w ^ 2 + m := by
  refine ⟨0, 325, ⟨0, 17, 6, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_326 :
    ∃ w m : ℕ, IsTerm m ∧ 326 = w ^ 2 + m := by
  refine ⟨0, 326, ⟨3, 14, 11, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_327 :
    ∃ w m : ℕ, IsTerm m ∧ 327 = w ^ 2 + m := by
  refine ⟨1, 326, ⟨3, 14, 11, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_328 :
    ∃ w m : ℕ, IsTerm m ∧ 328 = w ^ 2 + m := by
  refine ⟨0, 328, ⟨0, 18, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_329 :
    ∃ w m : ℕ, IsTerm m ∧ 329 = w ^ 2 + m := by
  refine ⟨1, 328, ⟨0, 18, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_330 :
    ∃ w m : ℕ, IsTerm m ∧ 330 = w ^ 2 + m := by
  refine ⟨2, 326, ⟨3, 14, 11, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_331 :
    ∃ w m : ℕ, IsTerm m ∧ 331 = w ^ 2 + m := by
  refine ⟨3, 322, ⟨13, 12, 3, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_332 :
    ∃ w m : ℕ, IsTerm m ∧ 332 = w ^ 2 + m := by
  refine ⟨2, 328, ⟨0, 18, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_333 :
    ∃ w m : ℕ, IsTerm m ∧ 333 = w ^ 2 + m := by
  refine ⟨0, 333, ⟨14, 4, 11, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_334 :
    ∃ w m : ℕ, IsTerm m ∧ 334 = w ^ 2 + m := by
  refine ⟨0, 334, ⟨1, 3, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_335 :
    ∃ w m : ℕ, IsTerm m ∧ 335 = w ^ 2 + m := by
  refine ⟨1, 334, ⟨1, 3, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_336 :
    ∃ w m : ℕ, IsTerm m ∧ 336 = w ^ 2 + m := by
  refine ⟨0, 336, ⟨8, 4, 16, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_337 :
    ∃ w m : ℕ, IsTerm m ∧ 337 = w ^ 2 + m := by
  refine ⟨1, 336, ⟨8, 4, 16, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_338 :
    ∃ w m : ℕ, IsTerm m ∧ 338 = w ^ 2 + m := by
  refine ⟨0, 338, ⟨16, 1, 9, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_339 :
    ∃ w m : ℕ, IsTerm m ∧ 339 = w ^ 2 + m := by
  refine ⟨0, 339, ⟨5, 17, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_340 :
    ∃ w m : ℕ, IsTerm m ∧ 340 = w ^ 2 + m := by
  refine ⟨1, 339, ⟨5, 17, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_341 :
    ∃ w m : ℕ, IsTerm m ∧ 341 = w ^ 2 + m := by
  refine ⟨0, 341, ⟨14, 9, 8, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_342 :
    ∃ w m : ℕ, IsTerm m ∧ 342 = w ^ 2 + m := by
  refine ⟨1, 341, ⟨14, 9, 8, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_343 :
    ∃ w m : ℕ, IsTerm m ∧ 343 = w ^ 2 + m := by
  refine ⟨2, 339, ⟨5, 17, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_344 :
    ∃ w m : ℕ, IsTerm m ∧ 344 = w ^ 2 + m := by
  refine ⟨0, 344, ⟨4, 2, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_345 :
    ∃ w m : ℕ, IsTerm m ∧ 345 = w ^ 2 + m := by
  refine ⟨0, 345, ⟨8, 16, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_346 :
    ∃ w m : ℕ, IsTerm m ∧ 346 = w ^ 2 + m := by
  refine ⟨0, 346, ⟨0, 15, 11, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_347 :
    ∃ w m : ℕ, IsTerm m ∧ 347 = w ^ 2 + m := by
  refine ⟨1, 346, ⟨0, 15, 11, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_348 :
    ∃ w m : ℕ, IsTerm m ∧ 348 = w ^ 2 + m := by
  refine ⟨2, 344, ⟨4, 2, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_349 :
    ∃ w m : ℕ, IsTerm m ∧ 349 = w ^ 2 + m := by
  refine ⟨0, 349, ⟨12, 13, 6, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_350 :
    ∃ w m : ℕ, IsTerm m ∧ 350 = w ^ 2 + m := by
  refine ⟨0, 350, ⟨5, 15, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_351 :
    ∃ w m : ℕ, IsTerm m ∧ 351 = w ^ 2 + m := by
  refine ⟨1, 350, ⟨5, 15, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_352 :
    ∃ w m : ℕ, IsTerm m ∧ 352 = w ^ 2 + m := by
  refine ⟨4, 336, ⟨8, 4, 16, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_353 :
    ∃ w m : ℕ, IsTerm m ∧ 353 = w ^ 2 + m := by
  refine ⟨0, 353, ⟨2, 18, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_354 :
    ∃ w m : ℕ, IsTerm m ∧ 354 = w ^ 2 + m := by
  refine ⟨0, 354, ⟨8, 17, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_355 :
    ∃ w m : ℕ, IsTerm m ∧ 355 = w ^ 2 + m := by
  refine ⟨0, 355, ⟨15, 7, 9, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_356 :
    ∃ w m : ℕ, IsTerm m ∧ 356 = w ^ 2 + m := by
  refine ⟨1, 355, ⟨15, 7, 9, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_357 :
    ∃ w m : ℕ, IsTerm m ∧ 357 = w ^ 2 + m := by
  refine ⟨2, 353, ⟨2, 18, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_358 :
    ∃ w m : ℕ, IsTerm m ∧ 358 = w ^ 2 + m := by
  refine ⟨2, 354, ⟨8, 17, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_359 :
    ∃ w m : ℕ, IsTerm m ∧ 359 = w ^ 2 + m := by
  refine ⟨2, 355, ⟨15, 7, 9, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_360 :
    ∃ w m : ℕ, IsTerm m ∧ 360 = w ^ 2 + m := by
  refine ⟨0, 360, ⟨2, 16, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_361 :
    ∃ w m : ℕ, IsTerm m ∧ 361 = w ^ 2 + m := by
  refine ⟨1, 360, ⟨2, 16, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_362 :
    ∃ w m : ℕ, IsTerm m ∧ 362 = w ^ 2 + m := by
  refine ⟨3, 353, ⟨2, 18, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_363 :
    ∃ w m : ℕ, IsTerm m ∧ 363 = w ^ 2 + m := by
  refine ⟨3, 354, ⟨8, 17, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_364 :
    ∃ w m : ℕ, IsTerm m ∧ 364 = w ^ 2 + m := by
  refine ⟨2, 360, ⟨2, 16, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_365 :
    ∃ w m : ℕ, IsTerm m ∧ 365 = w ^ 2 + m := by
  refine ⟨0, 365, ⟨19, 2, 0, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_366 :
    ∃ w m : ℕ, IsTerm m ∧ 366 = w ^ 2 + m := by
  refine ⟨0, 366, ⟨2, 1, 19, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_367 :
    ∃ w m : ℕ, IsTerm m ∧ 367 = w ^ 2 + m := by
  refine ⟨1, 366, ⟨2, 1, 19, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_368 :
    ∃ w m : ℕ, IsTerm m ∧ 368 = w ^ 2 + m := by
  refine ⟨8, 304, ⟨4, 12, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_369 :
    ∃ w m : ℕ, IsTerm m ∧ 369 = w ^ 2 + m := by
  refine ⟨2, 365, ⟨19, 2, 0, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_370 :
    ∃ w m : ℕ, IsTerm m ∧ 370 = w ^ 2 + m := by
  refine ⟨2, 366, ⟨2, 1, 19, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_371 :
    ∃ w m : ℕ, IsTerm m ∧ 371 = w ^ 2 + m := by
  refine ⟨0, 371, ⟨11, 15, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_372 :
    ∃ w m : ℕ, IsTerm m ∧ 372 = w ^ 2 + m := by
  refine ⟨1, 371, ⟨11, 15, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_373 :
    ∃ w m : ℕ, IsTerm m ∧ 373 = w ^ 2 + m := by
  refine ⟨0, 373, ⟨15, 2, 12, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_374 :
    ∃ w m : ℕ, IsTerm m ∧ 374 = w ^ 2 + m := by
  refine ⟨0, 374, ⟨7, 1, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_375 :
    ∃ w m : ℕ, IsTerm m ∧ 375 = w ^ 2 + m := by
  refine ⟨1, 374, ⟨7, 1, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_376 :
    ∃ w m : ℕ, IsTerm m ∧ 376 = w ^ 2 + m := by
  refine ⟨0, 376, ⟨12, 6, 14, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_377 :
    ∃ w m : ℕ, IsTerm m ∧ 377 = w ^ 2 + m := by
  refine ⟨0, 377, ⟨16, 11, 0, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_378 :
    ∃ w m : ℕ, IsTerm m ∧ 378 = w ^ 2 + m := by
  refine ⟨0, 378, ⟨11, 16, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_379 :
    ∃ w m : ℕ, IsTerm m ∧ 379 = w ^ 2 + m := by
  refine ⟨1, 378, ⟨11, 16, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_380 :
    ∃ w m : ℕ, IsTerm m ∧ 380 = w ^ 2 + m := by
  refine ⟨2, 376, ⟨12, 6, 14, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_381 :
    ∃ w m : ℕ, IsTerm m ∧ 381 = w ^ 2 + m := by
  refine ⟨0, 381, ⟨16, 5, 10, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_382 :
    ∃ w m : ℕ, IsTerm m ∧ 382 = w ^ 2 + m := by
  refine ⟨1, 381, ⟨16, 5, 10, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_383 :
    ∃ w m : ℕ, IsTerm m ∧ 383 = w ^ 2 + m := by
  refine ⟨3, 374, ⟨7, 1, 18, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_384 :
    ∃ w m : ℕ, IsTerm m ∧ 384 = w ^ 2 + m := by
  refine ⟨16, 128, ⟨0, 8, 8, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_385 :
    ∃ w m : ℕ, IsTerm m ∧ 385 = w ^ 2 + m := by
  refine ⟨2, 381, ⟨16, 5, 10, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_386 :
    ∃ w m : ℕ, IsTerm m ∧ 386 = w ^ 2 + m := by
  refine ⟨0, 386, ⟨4, 17, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_387 :
    ∃ w m : ℕ, IsTerm m ∧ 387 = w ^ 2 + m := by
  refine ⟨1, 386, ⟨4, 17, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_388 :
    ∃ w m : ℕ, IsTerm m ∧ 388 = w ^ 2 + m := by
  refine ⟨7, 339, ⟨5, 17, 5, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_389 :
    ∃ w m : ℕ, IsTerm m ∧ 389 = w ^ 2 + m := by
  refine ⟨0, 389, ⟨7, 18, 4, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_390 :
    ∃ w m : ℕ, IsTerm m ∧ 390 = w ^ 2 + m := by
  refine ⟨0, 390, ⟨11, 13, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_391 :
    ∃ w m : ℕ, IsTerm m ∧ 391 = w ^ 2 + m := by
  refine ⟨1, 390, ⟨11, 13, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_392 :
    ∃ w m : ℕ, IsTerm m ∧ 392 = w ^ 2 + m := by
  refine ⟨0, 392, ⟨18, 2, 8, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_393 :
    ∃ w m : ℕ, IsTerm m ∧ 393 = w ^ 2 + m := by
  refine ⟨0, 393, ⟨4, 19, 4, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_394 :
    ∃ w m : ℕ, IsTerm m ∧ 394 = w ^ 2 + m := by
  refine ⟨0, 394, ⟨13, 9, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_395 :
    ∃ w m : ℕ, IsTerm m ∧ 395 = w ^ 2 + m := by
  refine ⟨0, 395, ⟨19, 5, 3, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_396 :
    ∃ w m : ℕ, IsTerm m ∧ 396 = w ^ 2 + m := by
  refine ⟨1, 395, ⟨19, 5, 3, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_397 :
    ∃ w m : ℕ, IsTerm m ∧ 397 = w ^ 2 + m := by
  refine ⟨0, 397, ⟨19, 0, 6, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_398 :
    ∃ w m : ℕ, IsTerm m ∧ 398 = w ^ 2 + m := by
  refine ⟨0, 398, ⟨15, 13, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_399 :
    ∃ w m : ℕ, IsTerm m ∧ 399 = w ^ 2 + m := by
  refine ⟨1, 398, ⟨15, 13, 2, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_400 :
    ∃ w m : ℕ, IsTerm m ∧ 400 = w ^ 2 + m := by
  refine ⟨0, 400, ⟨0, 0, 20, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_401 :
    ∃ w m : ℕ, IsTerm m ∧ 401 = w ^ 2 + m := by
  refine ⟨0, 401, ⟨20, 0, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_402 :
    ∃ w m : ℕ, IsTerm m ∧ 402 = w ^ 2 + m := by
  refine ⟨1, 401, ⟨20, 0, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_403 :
    ∃ w m : ℕ, IsTerm m ∧ 403 = w ^ 2 + m := by
  refine ⟨3, 394, ⟨13, 9, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_404 :
    ∃ w m : ℕ, IsTerm m ∧ 404 = w ^ 2 + m := by
  refine ⟨2, 400, ⟨0, 0, 20, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_405 :
    ∃ w m : ℕ, IsTerm m ∧ 405 = w ^ 2 + m := by
  refine ⟨0, 405, ⟨10, 17, 4, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_406 :
    ∃ w m : ℕ, IsTerm m ∧ 406 = w ^ 2 + m := by
  refine ⟨0, 406, ⟨1, 18, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_407 :
    ∃ w m : ℕ, IsTerm m ∧ 407 = w ^ 2 + m := by
  refine ⟨1, 406, ⟨1, 18, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_408 :
    ∃ w m : ℕ, IsTerm m ∧ 408 = w ^ 2 + m := by
  refine ⟨0, 408, ⟨20, 2, 2, by decide, ⟨6, by decide⟩⟩, by decide⟩
private theorem exists_409 :
    ∃ w m : ℕ, IsTerm m ∧ 409 = w ^ 2 + m := by
  refine ⟨1, 408, ⟨20, 2, 2, by decide, ⟨6, by decide⟩⟩, by decide⟩
private theorem exists_410 :
    ∃ w m : ℕ, IsTerm m ∧ 410 = w ^ 2 + m := by
  refine ⟨0, 410, ⟨7, 19, 0, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_411 :
    ∃ w m : ℕ, IsTerm m ∧ 411 = w ^ 2 + m := by
  refine ⟨1, 410, ⟨7, 19, 0, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_412 :
    ∃ w m : ℕ, IsTerm m ∧ 412 = w ^ 2 + m := by
  refine ⟨2, 408, ⟨20, 2, 2, by decide, ⟨6, by decide⟩⟩, by decide⟩
private theorem exists_413 :
    ∃ w m : ℕ, IsTerm m ∧ 413 = w ^ 2 + m := by
  refine ⟨4, 397, ⟨19, 0, 6, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_414 :
    ∃ w m : ℕ, IsTerm m ∧ 414 = w ^ 2 + m := by
  refine ⟨0, 414, ⟨14, 7, 13, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_415 :
    ∃ w m : ℕ, IsTerm m ∧ 415 = w ^ 2 + m := by
  refine ⟨1, 414, ⟨14, 7, 13, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_416 :
    ∃ w m : ℕ, IsTerm m ∧ 416 = w ^ 2 + m := by
  refine ⟨0, 416, ⟨4, 20, 0, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_417 :
    ∃ w m : ℕ, IsTerm m ∧ 417 = w ^ 2 + m := by
  refine ⟨0, 417, ⟨1, 20, 4, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_418 :
    ∃ w m : ℕ, IsTerm m ∧ 418 = w ^ 2 + m := by
  refine ⟨1, 417, ⟨1, 20, 4, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_419 :
    ∃ w m : ℕ, IsTerm m ∧ 419 = w ^ 2 + m := by
  refine ⟨0, 419, ⟨3, 11, 17, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_420 :
    ∃ w m : ℕ, IsTerm m ∧ 420 = w ^ 2 + m := by
  refine ⟨1, 419, ⟨3, 11, 17, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_421 :
    ∃ w m : ℕ, IsTerm m ∧ 421 = w ^ 2 + m := by
  refine ⟨0, 421, ⟨4, 9, 18, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_422 :
    ∃ w m : ℕ, IsTerm m ∧ 422 = w ^ 2 + m := by
  refine ⟨0, 422, ⟨14, 15, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_423 :
    ∃ w m : ℕ, IsTerm m ∧ 423 = w ^ 2 + m := by
  refine ⟨1, 422, ⟨14, 15, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_424 :
    ∃ w m : ℕ, IsTerm m ∧ 424 = w ^ 2 + m := by
  refine ⟨0, 424, ⟨6, 18, 8, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_425 :
    ∃ w m : ℕ, IsTerm m ∧ 425 = w ^ 2 + m := by
  refine ⟨0, 425, ⟨1, 10, 18, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_426 :
    ∃ w m : ℕ, IsTerm m ∧ 426 = w ^ 2 + m := by
  refine ⟨1, 425, ⟨1, 10, 18, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_427 :
    ∃ w m : ℕ, IsTerm m ∧ 427 = w ^ 2 + m := by
  refine ⟨7, 378, ⟨11, 16, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_428 :
    ∃ w m : ℕ, IsTerm m ∧ 428 = w ^ 2 + m := by
  refine ⟨2, 424, ⟨6, 18, 8, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_429 :
    ∃ w m : ℕ, IsTerm m ∧ 429 = w ^ 2 + m := by
  refine ⟨0, 429, ⟨2, 8, 19, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_430 :
    ∃ w m : ℕ, IsTerm m ∧ 430 = w ^ 2 + m := by
  refine ⟨1, 429, ⟨2, 8, 19, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_431 :
    ∃ w m : ℕ, IsTerm m ∧ 431 = w ^ 2 + m := by
  refine ⟨3, 422, ⟨14, 15, 1, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_432 :
    ∃ w m : ℕ, IsTerm m ∧ 432 = w ^ 2 + m := by
  refine ⟨4, 416, ⟨4, 20, 0, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_433 :
    ∃ w m : ℕ, IsTerm m ∧ 433 = w ^ 2 + m := by
  refine ⟨0, 433, ⟨0, 12, 17, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_434 :
    ∃ w m : ℕ, IsTerm m ∧ 434 = w ^ 2 + m := by
  refine ⟨0, 434, ⟨3, 19, 8, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_435 :
    ∃ w m : ℕ, IsTerm m ∧ 435 = w ^ 2 + m := by
  refine ⟨0, 435, ⟨5, 7, 19, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_436 :
    ∃ w m : ℕ, IsTerm m ∧ 436 = w ^ 2 + m := by
  refine ⟨1, 435, ⟨5, 7, 19, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_437 :
    ∃ w m : ℕ, IsTerm m ∧ 437 = w ^ 2 + m := by
  refine ⟨0, 437, ⟨4, 14, 15, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_438 :
    ∃ w m : ℕ, IsTerm m ∧ 438 = w ^ 2 + m := by
  refine ⟨1, 437, ⟨4, 14, 15, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_439 :
    ∃ w m : ℕ, IsTerm m ∧ 439 = w ^ 2 + m := by
  refine ⟨2, 435, ⟨5, 7, 19, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_440 :
    ∃ w m : ℕ, IsTerm m ∧ 440 = w ^ 2 + m := by
  refine ⟨0, 440, ⟨14, 12, 10, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_441 :
    ∃ w m : ℕ, IsTerm m ∧ 441 = w ^ 2 + m := by
  refine ⟨0, 441, ⟨8, 11, 16, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_442 :
    ∃ w m : ℕ, IsTerm m ∧ 442 = w ^ 2 + m := by
  refine ⟨0, 442, ⟨1, 21, 0, by decide, ⟨8, by decide⟩⟩, by decide⟩
private theorem exists_443 :
    ∃ w m : ℕ, IsTerm m ∧ 443 = w ^ 2 + m := by
  refine ⟨0, 443, ⟨7, 13, 15, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_444 :
    ∃ w m : ℕ, IsTerm m ∧ 444 = w ^ 2 + m := by
  refine ⟨1, 443, ⟨7, 13, 15, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_445 :
    ∃ w m : ℕ, IsTerm m ∧ 445 = w ^ 2 + m := by
  refine ⟨0, 445, ⟨3, 6, 20, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_446 :
    ∃ w m : ℕ, IsTerm m ∧ 446 = w ^ 2 + m := by
  refine ⟨0, 446, ⟨13, 14, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_447 :
    ∃ w m : ℕ, IsTerm m ∧ 447 = w ^ 2 + m := by
  refine ⟨1, 446, ⟨13, 14, 9, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_448 :
    ∃ w m : ℕ, IsTerm m ∧ 448 = w ^ 2 + m := by
  refine ⟨12, 304, ⟨4, 12, 12, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_449 :
    ∃ w m : ℕ, IsTerm m ∧ 449 = w ^ 2 + m := by
  refine ⟨0, 449, ⟨0, 7, 20, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_450 :
    ∃ w m : ℕ, IsTerm m ∧ 450 = w ^ 2 + m := by
  refine ⟨0, 450, ⟨21, 0, 3, by decide, ⟨6, by decide⟩⟩, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
    ∃ w m : ℕ, OMA.S_oeis_a278560.IsTerm m ∧ n = w ^ 2 + m := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ w m : ℕ, IsTerm m ∧ n = w ^ 2 + m

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a278560_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a278560_R1_H2_R1

