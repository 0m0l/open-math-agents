import OMAReductions.R_oeis_a154800_R1_H2_R1
import Mathlib

/-
  Every k with 335 ≤ k ≤ 484 has a < b, a + b = k with 6a + 1 and 6b + 1 prime.
  The leftover is every such k > 484.
-/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1

private theorem exists_335 : ∃ a b : ℕ, a < b ∧ a + b = 335 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ a b : ℕ, a < b ∧ a + b = 336 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ a b : ℕ, a < b ∧ a + b = 337 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ a b : ℕ, a < b ∧ a + b = 338 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ a b : ℕ, a < b ∧ a + b = 339 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ a b : ℕ, a < b ∧ a + b = 340 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ a b : ℕ, a < b ∧ a + b = 341 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 338, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ a b : ℕ, a < b ∧ a + b = 342 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ a b : ℕ, a < b ∧ a + b = 343 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ a b : ℕ, a < b ∧ a + b = 344 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ a b : ℕ, a < b ∧ a + b = 345 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ a b : ℕ, a < b ∧ a + b = 346 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ a b : ℕ, a < b ∧ a + b = 347 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ a b : ℕ, a < b ∧ a + b = 348 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ a b : ℕ, a < b ∧ a + b = 349 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ a b : ℕ, a < b ∧ a + b = 350 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ a b : ℕ, a < b ∧ a + b = 351 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ a b : ℕ, a < b ∧ a + b = 352 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ a b : ℕ, a < b ∧ a + b = 353 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ a b : ℕ, a < b ∧ a + b = 354 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ a b : ℕ, a < b ∧ a + b = 355 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 352, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ a b : ℕ, a < b ∧ a + b = 356 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 355, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ a b : ℕ, a < b ∧ a + b = 357 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ a b : ℕ, a < b ∧ a + b = 358 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ a b : ℕ, a < b ∧ a + b = 359 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ a b : ℕ, a < b ∧ a + b = 360 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ a b : ℕ, a < b ∧ a + b = 361 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ a b : ℕ, a < b ∧ a + b = 362 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ a b : ℕ, a < b ∧ a + b = 363 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ a b : ℕ, a < b ∧ a + b = 364 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ a b : ℕ, a < b ∧ a + b = 365 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ a b : ℕ, a < b ∧ a + b = 366 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ a b : ℕ, a < b ∧ a + b = 367 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ a b : ℕ, a < b ∧ a + b = 368 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ a b : ℕ, a < b ∧ a + b = 369 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ a b : ℕ, a < b ∧ a + b = 370 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ a b : ℕ, a < b ∧ a + b = 371 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ a b : ℕ, a < b ∧ a + b = 372 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ a b : ℕ, a < b ∧ a + b = 373 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ a b : ℕ, a < b ∧ a + b = 374 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ a b : ℕ, a < b ∧ a + b = 375 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ a b : ℕ, a < b ∧ a + b = 376 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ a b : ℕ, a < b ∧ a + b = 377 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ a b : ℕ, a < b ∧ a + b = 378 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 375, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ a b : ℕ, a < b ∧ a + b = 379 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ a b : ℕ, a < b ∧ a + b = 380 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ a b : ℕ, a < b ∧ a + b = 381 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 380, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ a b : ℕ, a < b ∧ a + b = 382 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ a b : ℕ, a < b ∧ a + b = 383 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ a b : ℕ, a < b ∧ a + b = 384 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ a b : ℕ, a < b ∧ a + b = 385 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ a b : ℕ, a < b ∧ a + b = 386 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ a b : ℕ, a < b ∧ a + b = 387 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ a b : ℕ, a < b ∧ a + b = 388 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ a b : ℕ, a < b ∧ a + b = 389 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ a b : ℕ, a < b ∧ a + b = 390 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ a b : ℕ, a < b ∧ a + b = 391 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ a b : ℕ, a < b ∧ a + b = 392 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ a b : ℕ, a < b ∧ a + b = 393 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ a b : ℕ, a < b ∧ a + b = 394 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ a b : ℕ, a < b ∧ a + b = 395 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 390, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ a b : ℕ, a < b ∧ a + b = 396 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 395, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ a b : ℕ, a < b ∧ a + b = 397 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ a b : ℕ, a < b ∧ a + b = 398 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ a b : ℕ, a < b ∧ a + b = 399 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ a b : ℕ, a < b ∧ a + b = 400 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ a b : ℕ, a < b ∧ a + b = 401 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ a b : ℕ, a < b ∧ a + b = 402 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ a b : ℕ, a < b ∧ a + b = 403 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ a b : ℕ, a < b ∧ a + b = 404 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ a b : ℕ, a < b ∧ a + b = 405 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ a b : ℕ, a < b ∧ a + b = 406 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ a b : ℕ, a < b ∧ a + b = 407 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ a b : ℕ, a < b ∧ a + b = 408 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ a b : ℕ, a < b ∧ a + b = 409 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ a b : ℕ, a < b ∧ a + b = 410 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨12, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ a b : ℕ, a < b ∧ a + b = 411 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ a b : ℕ, a < b ∧ a + b = 412 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ a b : ℕ, a < b ∧ a + b = 413 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ a b : ℕ, a < b ∧ a + b = 414 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ a b : ℕ, a < b ∧ a + b = 415 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ a b : ℕ, a < b ∧ a + b = 416 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ a b : ℕ, a < b ∧ a + b = 417 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ a b : ℕ, a < b ∧ a + b = 418 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ a b : ℕ, a < b ∧ a + b = 419 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ a b : ℕ, a < b ∧ a + b = 420 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ a b : ℕ, a < b ∧ a + b = 421 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ a b : ℕ, a < b ∧ a + b = 422 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ a b : ℕ, a < b ∧ a + b = 423 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ a b : ℕ, a < b ∧ a + b = 424 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ a b : ℕ, a < b ∧ a + b = 425 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ a b : ℕ, a < b ∧ a + b = 426 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ a b : ℕ, a < b ∧ a + b = 427 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ a b : ℕ, a < b ∧ a + b = 428 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ a b : ℕ, a < b ∧ a + b = 429 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ a b : ℕ, a < b ∧ a + b = 430 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 425, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ a b : ℕ, a < b ∧ a + b = 431 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ a b : ℕ, a < b ∧ a + b = 432 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ a b : ℕ, a < b ∧ a + b = 433 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ a b : ℕ, a < b ∧ a + b = 434 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ a b : ℕ, a < b ∧ a + b = 435 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ a b : ℕ, a < b ∧ a + b = 436 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 426, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ a b : ℕ, a < b ∧ a + b = 437 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ a b : ℕ, a < b ∧ a + b = 438 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ a b : ℕ, a < b ∧ a + b = 439 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ a b : ℕ, a < b ∧ a + b = 440 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨17, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ a b : ℕ, a < b ∧ a + b = 441 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ a b : ℕ, a < b ∧ a + b = 442 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ a b : ℕ, a < b ∧ a + b = 443 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ a b : ℕ, a < b ∧ a + b = 444 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ a b : ℕ, a < b ∧ a + b = 445 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ a b : ℕ, a < b ∧ a + b = 446 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 445, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ a b : ℕ, a < b ∧ a + b = 447 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 446, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ a b : ℕ, a < b ∧ a + b = 448 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ a b : ℕ, a < b ∧ a + b = 449 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ a b : ℕ, a < b ∧ a + b = 450 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ a b : ℕ, a < b ∧ a + b = 451 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ a b : ℕ, a < b ∧ a + b = 452 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ a b : ℕ, a < b ∧ a + b = 453 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ a b : ℕ, a < b ∧ a + b = 454 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ a b : ℕ, a < b ∧ a + b = 455 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ a b : ℕ, a < b ∧ a + b = 456 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ a b : ℕ, a < b ∧ a + b = 457 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ a b : ℕ, a < b ∧ a + b = 458 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ a b : ℕ, a < b ∧ a + b = 459 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ a b : ℕ, a < b ∧ a + b = 460 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ a b : ℕ, a < b ∧ a + b = 461 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ a b : ℕ, a < b ∧ a + b = 462 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ a b : ℕ, a < b ∧ a + b = 463 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ a b : ℕ, a < b ∧ a + b = 464 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ a b : ℕ, a < b ∧ a + b = 465 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ a b : ℕ, a < b ∧ a + b = 466 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 465, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ a b : ℕ, a < b ∧ a + b = 467 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 466, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ a b : ℕ, a < b ∧ a + b = 468 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ a b : ℕ, a < b ∧ a + b = 469 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ a b : ℕ, a < b ∧ a + b = 470 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ a b : ℕ, a < b ∧ a + b = 471 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 466, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ a b : ℕ, a < b ∧ a + b = 472 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ a b : ℕ, a < b ∧ a + b = 473 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ a b : ℕ, a < b ∧ a + b = 474 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ a b : ℕ, a < b ∧ a + b = 475 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ a b : ℕ, a < b ∧ a + b = 476 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 475, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ a b : ℕ, a < b ∧ a + b = 477 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ a b : ℕ, a < b ∧ a + b = 478 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ a b : ℕ, a < b ∧ a + b = 479 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ a b : ℕ, a < b ∧ a + b = 480 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 475, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ a b : ℕ, a < b ∧ a + b = 481 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ a b : ℕ, a < b ∧ a + b = 482 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ a b : ℕ, a < b ∧ a + b = 483 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ a b : ℕ, a < b ∧ a + b = 484 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_335_354 (k : ℕ) (hlo : 335 ≤ k) (hhi : k ≤ 354) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
private theorem exists_block_355_374 (k : ℕ) (hlo : 355 ≤ k) (hhi : k ≤ 374) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
private theorem exists_block_375_394 (k : ℕ) (hlo : 375 ≤ k) (hhi : k ≤ 394) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
private theorem exists_block_395_414 (k : ℕ) (hlo : 395 ≤ k) (hhi : k ≤ 414) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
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
private theorem exists_block_415_434 (k : ℕ) (hlo : 415 ≤ k) (hhi : k ≤ 434) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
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
private theorem exists_block_435_454 (k : ℕ) (hlo : 435 ≤ k) (hhi : k ≤ 454) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
private theorem exists_block_455_474 (k : ℕ) (hlo : 455 ≤ k) (hhi : k ≤ 474) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
private theorem exists_block_475_484 (k : ℕ) (hlo : 475 ≤ k) (hhi : k ≤ 484) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484

private theorem exists_of_range (k : ℕ) (hn : 334 < k) (hN : k ≤ 484) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 355 with h355 | h355
  · exact exists_block_335_354 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h355)
  rcases Nat.lt_or_ge k 375 with h375 | h375
  · exact exists_block_355_374 k h355 (Nat.lt_succ_iff.mp h375)
  rcases Nat.lt_or_ge k 395 with h395 | h395
  · exact exists_block_375_394 k h375 (Nat.lt_succ_iff.mp h395)
  rcases Nat.lt_or_ge k 415 with h415 | h415
  · exact exists_block_395_414 k h395 (Nat.lt_succ_iff.mp h415)
  rcases Nat.lt_or_ge k 435 with h435 | h435
  · exact exists_block_415_434 k h415 (Nat.lt_succ_iff.mp h435)
  rcases Nat.lt_or_ge k 455 with h455 | h455
  · exact exists_block_435_454 k h435 (Nat.lt_succ_iff.mp h455)
  rcases Nat.lt_or_ge k 475 with h475 | h475
  · exact exists_block_455_474 k h455 (Nat.lt_succ_iff.mp h475)
  exact exists_block_475_484 k h475 hN

def H1 : Prop :=
  ∀ k : ℕ, 335 ≤ k → k ≤ 484 → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 484 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1.H2 := by
  intro h1 h2 k hk hn
  rcases Nat.lt_or_ge 484 k with h | h
  · exact h2 k h hn
  · exact h1 k hk h

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1
