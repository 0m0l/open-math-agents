import OMAReductions.R_oeis_a193101_R1
import Mathlib

open OMA.S_oeis_a193101

/-
  Every n with 300 < n ≤ 450 is a sum of five values of f m = (m^3+5m)/6.
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a193101_R1_H2_R1

private theorem exists_301 :
    ∃ a b c d e : ℕ, 301 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 2, 12, by decide⟩
private theorem exists_302 :
    ∃ a b c d e : ℕ, 302 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 2, 12, by decide⟩
private theorem exists_303 :
    ∃ a b c d e : ℕ, 303 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 2, 12, by decide⟩
private theorem exists_304 :
    ∃ a b c d e : ℕ, 304 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 9, 10, by decide⟩
private theorem exists_305 :
    ∃ a b c d e : ℕ, 305 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 3, 12, by decide⟩
private theorem exists_306 :
    ∃ a b c d e : ℕ, 306 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 3, 12, by decide⟩
private theorem exists_307 :
    ∃ a b c d e : ℕ, 307 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 9, 10, by decide⟩
private theorem exists_308 :
    ∃ a b c d e : ℕ, 308 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 3, 12, by decide⟩
private theorem exists_309 :
    ∃ a b c d e : ℕ, 309 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 3, 12, by decide⟩
private theorem exists_310 :
    ∃ a b c d e : ℕ, 310 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 2, 9, 10, by decide⟩
private theorem exists_311 :
    ∃ a b c d e : ℕ, 311 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 9, 10, by decide⟩
private theorem exists_312 :
    ∃ a b c d e : ℕ, 312 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 4, 12, by decide⟩
private theorem exists_313 :
    ∃ a b c d e : ℕ, 313 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 4, 12, by decide⟩
private theorem exists_314 :
    ∃ a b c d e : ℕ, 314 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 4, 12, by decide⟩
private theorem exists_315 :
    ∃ a b c d e : ℕ, 315 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 4, 12, by decide⟩
private theorem exists_316 :
    ∃ a b c d e : ℕ, 316 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 4, 12, by decide⟩
private theorem exists_317 :
    ∃ a b c d e : ℕ, 317 = f a + f b + f c + f d + f e := by
  refine ⟨0, 5, 5, 8, 10, by decide⟩
private theorem exists_318 :
    ∃ a b c d e : ℕ, 318 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 9, 10, by decide⟩
private theorem exists_319 :
    ∃ a b c d e : ℕ, 319 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 4, 12, by decide⟩
private theorem exists_320 :
    ∃ a b c d e : ℕ, 320 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 4, 12, by decide⟩
private theorem exists_321 :
    ∃ a b c d e : ℕ, 321 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 7, 9, 9, by decide⟩
private theorem exists_322 :
    ∃ a b c d e : ℕ, 322 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 7, 9, 9, by decide⟩
private theorem exists_323 :
    ∃ a b c d e : ℕ, 323 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 5, 12, by decide⟩
private theorem exists_324 :
    ∃ a b c d e : ℕ, 324 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 5, 12, by decide⟩
private theorem exists_325 :
    ∃ a b c d e : ℕ, 325 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 5, 12, by decide⟩
private theorem exists_326 :
    ∃ a b c d e : ℕ, 326 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 5, 12, by decide⟩
private theorem exists_327 :
    ∃ a b c d e : ℕ, 327 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 5, 12, by decide⟩
private theorem exists_328 :
    ∃ a b c d e : ℕ, 328 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 7, 9, 9, by decide⟩
private theorem exists_329 :
    ∃ a b c d e : ℕ, 329 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 5, 9, 10, by decide⟩
private theorem exists_330 :
    ∃ a b c d e : ℕ, 330 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 5, 12, by decide⟩
private theorem exists_331 :
    ∃ a b c d e : ℕ, 331 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 5, 12, by decide⟩
private theorem exists_332 :
    ∃ a b c d e : ℕ, 332 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 5, 9, 10, by decide⟩
private theorem exists_333 :
    ∃ a b c d e : ℕ, 333 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 5, 12, by decide⟩
private theorem exists_334 :
    ∃ a b c d e : ℕ, 334 = f a + f b + f c + f d + f e := by
  refine ⟨1, 2, 3, 5, 12, by decide⟩
private theorem exists_335 :
    ∃ a b c d e : ℕ, 335 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 6, 7, 11, by decide⟩
private theorem exists_336 :
    ∃ a b c d e : ℕ, 336 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 6, 7, 11, by decide⟩
private theorem exists_337 :
    ∃ a b c d e : ℕ, 337 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 5, 12, by decide⟩
private theorem exists_338 :
    ∃ a b c d e : ℕ, 338 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 4, 5, 12, by decide⟩
private theorem exists_339 :
    ∃ a b c d e : ℕ, 339 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 6, 12, by decide⟩
private theorem exists_340 :
    ∃ a b c d e : ℕ, 340 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 6, 12, by decide⟩
private theorem exists_341 :
    ∃ a b c d e : ℕ, 341 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 6, 12, by decide⟩
private theorem exists_342 :
    ∃ a b c d e : ℕ, 342 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 6, 12, by decide⟩
private theorem exists_343 :
    ∃ a b c d e : ℕ, 343 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 6, 12, by decide⟩
private theorem exists_344 :
    ∃ a b c d e : ℕ, 344 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 4, 5, 12, by decide⟩
private theorem exists_345 :
    ∃ a b c d e : ℕ, 345 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 6, 9, 10, by decide⟩
private theorem exists_346 :
    ∃ a b c d e : ℕ, 346 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 6, 12, by decide⟩
private theorem exists_347 :
    ∃ a b c d e : ℕ, 347 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 6, 12, by decide⟩
private theorem exists_348 :
    ∃ a b c d e : ℕ, 348 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 5, 5, 12, by decide⟩
private theorem exists_349 :
    ∃ a b c d e : ℕ, 349 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 5, 5, 12, by decide⟩
private theorem exists_350 :
    ∃ a b c d e : ℕ, 350 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 10, 10, by decide⟩
private theorem exists_351 :
    ∃ a b c d e : ℕ, 351 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 10, 10, by decide⟩
private theorem exists_352 :
    ∃ a b c d e : ℕ, 352 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 10, 10, by decide⟩
private theorem exists_353 :
    ∃ a b c d e : ℕ, 353 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 10, 10, by decide⟩
private theorem exists_354 :
    ∃ a b c d e : ℕ, 354 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 10, 10, by decide⟩
private theorem exists_355 :
    ∃ a b c d e : ℕ, 355 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 5, 5, 12, by decide⟩
private theorem exists_356 :
    ∃ a b c d e : ℕ, 356 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 2, 10, 10, by decide⟩
private theorem exists_357 :
    ∃ a b c d e : ℕ, 357 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 10, 10, by decide⟩
private theorem exists_358 :
    ∃ a b c d e : ℕ, 358 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 10, 10, by decide⟩
private theorem exists_359 :
    ∃ a b c d e : ℕ, 359 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 8, 8, 10, by decide⟩
private theorem exists_360 :
    ∃ a b c d e : ℕ, 360 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 9, 11, by decide⟩
private theorem exists_361 :
    ∃ a b c d e : ℕ, 361 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 7, 12, by decide⟩
private theorem exists_362 :
    ∃ a b c d e : ℕ, 362 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 7, 12, by decide⟩
private theorem exists_363 :
    ∃ a b c d e : ℕ, 363 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 9, 11, by decide⟩
private theorem exists_364 :
    ∃ a b c d e : ℕ, 364 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 7, 12, by decide⟩
private theorem exists_365 :
    ∃ a b c d e : ℕ, 365 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 7, 12, by decide⟩
private theorem exists_366 :
    ∃ a b c d e : ℕ, 366 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 2, 9, 11, by decide⟩
private theorem exists_367 :
    ∃ a b c d e : ℕ, 367 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 9, 11, by decide⟩
private theorem exists_368 :
    ∃ a b c d e : ℕ, 368 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 7, 12, by decide⟩
private theorem exists_369 :
    ∃ a b c d e : ℕ, 369 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 7, 12, by decide⟩
private theorem exists_370 :
    ∃ a b c d e : ℕ, 370 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 9, 11, by decide⟩
private theorem exists_371 :
    ∃ a b c d e : ℕ, 371 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 7, 12, by decide⟩
private theorem exists_372 :
    ∃ a b c d e : ℕ, 372 = f a + f b + f c + f d + f e := by
  refine ⟨1, 2, 3, 7, 12, by decide⟩
private theorem exists_373 :
    ∃ a b c d e : ℕ, 373 = f a + f b + f c + f d + f e := by
  refine ⟨0, 4, 8, 8, 10, by decide⟩
private theorem exists_374 :
    ∃ a b c d e : ℕ, 374 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 9, 11, by decide⟩
private theorem exists_375 :
    ∃ a b c d e : ℕ, 375 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 7, 12, by decide⟩
private theorem exists_376 :
    ∃ a b c d e : ℕ, 376 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 4, 7, 12, by decide⟩
private theorem exists_377 :
    ∃ a b c d e : ℕ, 377 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 0, 13, by decide⟩
private theorem exists_378 :
    ∃ a b c d e : ℕ, 378 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 1, 13, by decide⟩
private theorem exists_379 :
    ∃ a b c d e : ℕ, 379 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 1, 13, by decide⟩
private theorem exists_380 :
    ∃ a b c d e : ℕ, 380 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 2, 13, by decide⟩
private theorem exists_381 :
    ∃ a b c d e : ℕ, 381 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 2, 13, by decide⟩
private theorem exists_382 :
    ∃ a b c d e : ℕ, 382 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 2, 13, by decide⟩
private theorem exists_383 :
    ∃ a b c d e : ℕ, 383 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 2, 13, by decide⟩
private theorem exists_384 :
    ∃ a b c d e : ℕ, 384 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 3, 13, by decide⟩
private theorem exists_385 :
    ∃ a b c d e : ℕ, 385 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 3, 13, by decide⟩
private theorem exists_386 :
    ∃ a b c d e : ℕ, 386 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 5, 7, 12, by decide⟩
private theorem exists_387 :
    ∃ a b c d e : ℕ, 387 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 3, 13, by decide⟩
private theorem exists_388 :
    ∃ a b c d e : ℕ, 388 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 3, 13, by decide⟩
private theorem exists_389 :
    ∃ a b c d e : ℕ, 389 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 5, 7, 12, by decide⟩
private theorem exists_390 :
    ∃ a b c d e : ℕ, 390 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 8, 12, by decide⟩
private theorem exists_391 :
    ∃ a b c d e : ℕ, 391 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 4, 13, by decide⟩
private theorem exists_392 :
    ∃ a b c d e : ℕ, 392 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 4, 13, by decide⟩
private theorem exists_393 :
    ∃ a b c d e : ℕ, 393 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 8, 12, by decide⟩
private theorem exists_394 :
    ∃ a b c d e : ℕ, 394 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 4, 13, by decide⟩
private theorem exists_395 :
    ∃ a b c d e : ℕ, 395 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 4, 13, by decide⟩
private theorem exists_396 :
    ∃ a b c d e : ℕ, 396 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 8, 9, 10, by decide⟩
private theorem exists_397 :
    ∃ a b c d e : ℕ, 397 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 8, 12, by decide⟩
private theorem exists_398 :
    ∃ a b c d e : ℕ, 398 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 4, 13, by decide⟩
private theorem exists_399 :
    ∃ a b c d e : ℕ, 399 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 4, 13, by decide⟩
private theorem exists_400 :
    ∃ a b c d e : ℕ, 400 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 8, 12, by decide⟩
private theorem exists_401 :
    ∃ a b c d e : ℕ, 401 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 6, 9, 11, by decide⟩
private theorem exists_402 :
    ∃ a b c d e : ℕ, 402 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 5, 13, by decide⟩
private theorem exists_403 :
    ∃ a b c d e : ℕ, 403 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 5, 13, by decide⟩
private theorem exists_404 :
    ∃ a b c d e : ℕ, 404 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 8, 12, by decide⟩
private theorem exists_405 :
    ∃ a b c d e : ℕ, 405 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 5, 13, by decide⟩
private theorem exists_406 :
    ∃ a b c d e : ℕ, 406 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 10, 11, by decide⟩
private theorem exists_407 :
    ∃ a b c d e : ℕ, 407 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 10, 11, by decide⟩
private theorem exists_408 :
    ∃ a b c d e : ℕ, 408 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 10, 11, by decide⟩
private theorem exists_409 :
    ∃ a b c d e : ℕ, 409 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 10, 11, by decide⟩
private theorem exists_410 :
    ∃ a b c d e : ℕ, 410 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 10, 11, by decide⟩
private theorem exists_411 :
    ∃ a b c d e : ℕ, 411 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 4, 8, 12, by decide⟩
private theorem exists_412 :
    ∃ a b c d e : ℕ, 412 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 2, 10, 11, by decide⟩
private theorem exists_413 :
    ∃ a b c d e : ℕ, 413 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 10, 11, by decide⟩
private theorem exists_414 :
    ∃ a b c d e : ℕ, 414 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 10, 11, by decide⟩
private theorem exists_415 :
    ∃ a b c d e : ℕ, 415 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 5, 8, 12, by decide⟩
private theorem exists_416 :
    ∃ a b c d e : ℕ, 416 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 5, 13, by decide⟩
private theorem exists_417 :
    ∃ a b c d e : ℕ, 417 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 4, 5, 13, by decide⟩
private theorem exists_418 :
    ∃ a b c d e : ℕ, 418 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 6, 13, by decide⟩
private theorem exists_419 :
    ∃ a b c d e : ℕ, 419 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 6, 13, by decide⟩
private theorem exists_420 :
    ∃ a b c d e : ℕ, 420 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 10, 11, by decide⟩
private theorem exists_421 :
    ∃ a b c d e : ℕ, 421 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 6, 13, by decide⟩
private theorem exists_422 :
    ∃ a b c d e : ℕ, 422 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 6, 13, by decide⟩
private theorem exists_423 :
    ∃ a b c d e : ℕ, 423 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 7, 9, 11, by decide⟩
private theorem exists_424 :
    ∃ a b c d e : ℕ, 424 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 7, 7, 12, by decide⟩
private theorem exists_425 :
    ∃ a b c d e : ℕ, 425 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 6, 13, by decide⟩
private theorem exists_426 :
    ∃ a b c d e : ℕ, 426 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 6, 13, by decide⟩
private theorem exists_427 :
    ∃ a b c d e : ℕ, 427 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 9, 12, by decide⟩
private theorem exists_428 :
    ∃ a b c d e : ℕ, 428 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 9, 12, by decide⟩
private theorem exists_429 :
    ∃ a b c d e : ℕ, 429 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 1, 9, 12, by decide⟩
private theorem exists_430 :
    ∃ a b c d e : ℕ, 430 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 9, 12, by decide⟩
private theorem exists_431 :
    ∃ a b c d e : ℕ, 431 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 5, 10, 11, by decide⟩
private theorem exists_432 :
    ∃ a b c d e : ℕ, 432 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 4, 6, 13, by decide⟩
private theorem exists_433 :
    ∃ a b c d e : ℕ, 433 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 9, 9, 10, by decide⟩
private theorem exists_434 :
    ∃ a b c d e : ℕ, 434 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 9, 12, by decide⟩
private theorem exists_435 :
    ∃ a b c d e : ℕ, 435 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 9, 12, by decide⟩
private theorem exists_436 :
    ∃ a b c d e : ℕ, 436 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 9, 9, 10, by decide⟩
private theorem exists_437 :
    ∃ a b c d e : ℕ, 437 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 9, 12, by decide⟩
private theorem exists_438 :
    ∃ a b c d e : ℕ, 438 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 5, 10, 11, by decide⟩
private theorem exists_439 :
    ∃ a b c d e : ℕ, 439 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 4, 6, 13, by decide⟩
private theorem exists_440 :
    ∃ a b c d e : ℕ, 440 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 0, 7, 13, by decide⟩
private theorem exists_441 :
    ∃ a b c d e : ℕ, 441 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 1, 7, 13, by decide⟩
private theorem exists_442 :
    ∃ a b c d e : ℕ, 442 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 8, 10, 10, by decide⟩
private theorem exists_443 :
    ∃ a b c d e : ℕ, 443 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 2, 7, 13, by decide⟩
private theorem exists_444 :
    ∃ a b c d e : ℕ, 444 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 2, 7, 13, by decide⟩
private theorem exists_445 :
    ∃ a b c d e : ℕ, 445 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 8, 10, 10, by decide⟩
private theorem exists_446 :
    ∃ a b c d e : ℕ, 446 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 2, 7, 13, by decide⟩
private theorem exists_447 :
    ∃ a b c d e : ℕ, 447 = f a + f b + f c + f d + f e := by
  refine ⟨0, 0, 3, 7, 13, by decide⟩
private theorem exists_448 :
    ∃ a b c d e : ℕ, 448 = f a + f b + f c + f d + f e := by
  refine ⟨0, 1, 3, 7, 13, by decide⟩
private theorem exists_449 :
    ∃ a b c d e : ℕ, 449 = f a + f b + f c + f d + f e := by
  refine ⟨0, 3, 8, 10, 10, by decide⟩
private theorem exists_450 :
    ∃ a b c d e : ℕ, 450 = f a + f b + f c + f d + f e := by
  refine ⟨0, 2, 3, 7, 13, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
    ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ a b c d e : ℕ, n = f a + f b + f c + f d + f e

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a193101_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a193101_R1_H2_R1

