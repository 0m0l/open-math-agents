import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1 at n = 471 (cases in [322, 471]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_322 (hup : 322 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 322 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hup : 323 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 323 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 318, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hup : 324 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 324 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (hup : 325 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 325 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hup : 326 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 326 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hup : 327 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 327 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 326, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hup : 328 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 328 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hup : 329 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 329 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hup : 330 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 330 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hup : 331 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 331 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hup : 332 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 332 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hup : 333 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 333 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 329, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hup : 334 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 334 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hup : 335 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 335 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hup : 336 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 336 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hup : 337 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 337 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hup : 338 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 338 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hup : 339 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 339 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hup : 340 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 340 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hup : 341 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 341 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hup : 342 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 342 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hup : 343 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 343 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hup : 344 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 344 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hup : 345 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 345 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hup : 346 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 346 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hup : 347 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 347 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hup : 348 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 348 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hup : 349 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 349 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hup : 350 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 350 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hup : 351 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 351 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hup : 352 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 352 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hup : 353 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 353 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 345, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hup : 354 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 354 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hup : 355 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 355 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hup : 356 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 356 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hup : 357 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 357 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨22, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hup : 358 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 358 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 355, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hup : 359 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 359 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hup : 360 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 360 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hup : 361 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 361 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hup : 362 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 362 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hup : 363 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 363 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hup : 364 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 364 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hup : 365 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 365 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hup : 366 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 366 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hup : 367 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 367 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hup : 368 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 368 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hup : 369 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 369 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hup : 370 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 370 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 369, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hup : 371 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 371 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨17, 354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hup : 372 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 372 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hup : 373 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 373 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hup : 374 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 374 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hup : 375 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 375 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hup : 376 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 376 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hup : 377 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 377 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 366, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hup : 378 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 378 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hup : 379 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 379 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hup : 380 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 380 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hup : 381 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 381 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hup : 382 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 382 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 376, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hup : 383 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 383 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hup : 384 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 384 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (hup : 385 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 385 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hup : 386 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 386 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hup : 387 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 387 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hup : 388 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 388 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hup : 389 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 389 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hup : 390 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 390 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hup : 391 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 391 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hup : 392 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 392 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hup : 393 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 393 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hup : 394 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 394 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hup : 395 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 395 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hup : 396 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 396 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hup : 397 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 397 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hup : 398 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 398 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hup : 399 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 399 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hup : 400 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 400 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (hup : 401 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 401 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hup : 402 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 402 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 400, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hup : 403 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 403 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hup : 404 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 404 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 402, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hup : 405 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 405 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 404, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hup : 406 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 406 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hup : 407 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 407 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hup : 408 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 408 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hup : 409 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 409 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hup : 410 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 410 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hup : 411 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 411 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hup : 412 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 412 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hup : 413 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 413 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hup : 414 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 414 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hup : 415 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 415 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hup : 416 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 416 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (hup : 417 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 417 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hup : 418 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 418 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hup : 419 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 419 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hup : 420 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 420 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hup : 421 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 421 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hup : 422 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 422 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 416, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hup : 423 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 423 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hup : 424 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 424 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hup : 425 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 425 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hup : 426 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 426 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hup : 427 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 427 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hup : 428 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 428 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hup : 429 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 429 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 428, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hup : 430 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 430 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hup : 431 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 431 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hup : 432 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 432 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hup : 433 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 433 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hup : 434 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 434 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨20, 414, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hup : 435 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 435 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hup : 436 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 436 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hup : 437 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 437 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hup : 438 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 438 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hup : 439 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 439 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hup : 440 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 440 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hup : 441 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 441 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hup : 442 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 442 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hup : 443 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 443 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 435, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hup : 444 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 444 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hup : 445 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 445 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hup : 446 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 446 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 444, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hup : 447 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 447 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 442, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hup : 448 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 448 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 445, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hup : 449 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 449 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hup : 450 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 450 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (hup : 451 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 451 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (hup : 452 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 452 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 450, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hup : 453 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 453 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hup : 454 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 454 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hup : 455 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 455 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hup : 456 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 456 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hup : 457 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 457 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hup : 458 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 458 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hup : 459 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 459 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hup : 460 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 460 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hup : 461 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 461 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hup : 462 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 462 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hup : 463 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 463 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hup : 464 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 464 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (hup : 465 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 465 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hup : 466 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 466 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hup : 467 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 467 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hup : 468 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 468 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hup : 469 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 469 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hup : 470 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 470 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 468, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hup : 471 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 471 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 470, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_322_346 (n : ℕ) (hlo : 322 ≤ n) (hhi : n ≤ 346) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
private theorem block_347_371 (n : ℕ) (hlo : 347 ≤ n) (hhi : n ≤ 371) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
private theorem block_372_396 (n : ℕ) (hlo : 372 ≤ n) (hhi : n ≤ 396) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
private theorem block_397_421 (n : ℕ) (hlo : 397 ≤ n) (hhi : n ≤ 421) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
private theorem block_422_446 (n : ℕ) (hlo : 422 ≤ n) (hhi : n ≤ 446) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
private theorem block_447_471 (n : ℕ) (hlo : 447 ≤ n) (hhi : n ≤ 471) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0

private theorem of_range (n : ℕ) (hlo : 322 ≤ n) (hN : n ≤ 471) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 347 with h347 | h347
  · exact block_322_346 n hlo (Nat.lt_succ_iff.mp h347) h0
  rcases Nat.lt_or_ge n 372 with h372 | h372
  · exact block_347_371 n h347 (Nat.lt_succ_iff.mp h372) h0
  rcases Nat.lt_or_ge n 397 with h397 | h397
  · exact block_372_396 n h372 (Nat.lt_succ_iff.mp h397) h0
  rcases Nat.lt_or_ge n 422 with h422 | h422
  · exact block_397_421 n h397 (Nat.lt_succ_iff.mp h422) h0
  rcases Nat.lt_or_ge n 447 with h447 | h447
  · exact block_422_446 n h422 (Nat.lt_succ_iff.mp h447) h0
  exact block_447_471 n h447 hN h0

def H1 : Prop := ∀ n : ℕ, 321 < n → n ≤ 471 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 471 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 322 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 471
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1
