import OMAReductions.R_oeis_a160325_R1_H2_R1
import Mathlib

/-
  Every n with 351 ≤ n ≤ 500 satisfies oeis-a160325.R1.H2.R1.H2.
  The leftover is every n > 500.
-/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1

private theorem exists_351 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 351 :=
  ⟨26, 0, 0, by norm_num⟩
private theorem exists_352 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 352 :=
  ⟨26, 0, 1, by norm_num⟩
private theorem exists_353 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 353 :=
  ⟨11, 0, 14, by norm_num⟩
private theorem exists_354 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 354 :=
  ⟨13, 2, 13, by norm_num⟩
private theorem exists_355 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 355 :=
  ⟨20, 0, 10, by norm_num⟩
private theorem exists_356 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 356 :=
  ⟨26, 0, 2, by norm_num⟩
private theorem exists_357 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 357 :=
  ⟨11, 1, 14, by norm_num⟩
private theorem exists_358 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 358 :=
  ⟨7, 0, 15, by norm_num⟩
private theorem exists_359 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 359 :=
  ⟨20, 1, 10, by norm_num⟩
private theorem exists_360 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 360 :=
  ⟨25, 0, 5, by norm_num⟩
private theorem exists_361 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 361 :=
  ⟨22, 2, 8, by norm_num⟩
private theorem exists_362 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 362 :=
  ⟨7, 1, 15, by norm_num⟩
private theorem exists_363 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 363 :=
  ⟨26, 0, 3, by norm_num⟩
private theorem exists_364 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 364 :=
  ⟨25, 1, 5, by norm_num⟩
private theorem exists_365 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 365 :=
  ⟨12, 0, 14, by norm_num⟩
private theorem exists_366 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 366 :=
  ⟨19, 0, 11, by norm_num⟩
private theorem exists_367 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 367 :=
  ⟨15, 0, 13, by norm_num⟩
private theorem exists_368 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 368 :=
  ⟨23, 0, 8, by norm_num⟩
private theorem exists_369 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 369 :=
  ⟨12, 1, 14, by norm_num⟩
private theorem exists_370 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 370 :=
  ⟨24, 0, 7, by norm_num⟩
private theorem exists_371 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 371 :=
  ⟨15, 1, 13, by norm_num⟩
private theorem exists_372 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 372 :=
  ⟨23, 1, 8, by norm_num⟩
private theorem exists_373 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 373 :=
  ⟨26, 0, 4, by norm_num⟩
private theorem exists_374 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 374 :=
  ⟨24, 1, 7, by norm_num⟩
private theorem exists_375 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 375 :=
  ⟨9, 0, 15, by norm_num⟩
private theorem exists_376 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 376 :=
  ⟨25, 0, 6, by norm_num⟩
private theorem exists_377 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 377 :=
  ⟨1, 0, 16, by norm_num⟩
private theorem exists_378 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 378 :=
  ⟨27, 0, 0, by norm_num⟩
private theorem exists_379 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 379 :=
  ⟨27, 0, 1, by norm_num⟩
private theorem exists_380 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 380 :=
  ⟨25, 1, 6, by norm_num⟩
private theorem exists_381 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 381 :=
  ⟨18, 0, 12, by norm_num⟩
private theorem exists_382 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 382 :=
  ⟨3, 0, 16, by norm_num⟩
private theorem exists_383 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 383 :=
  ⟨27, 0, 2, by norm_num⟩
private theorem exists_384 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 384 :=
  ⟨23, 2, 8, by norm_num⟩
private theorem exists_385 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 385 :=
  ⟨10, 0, 15, by norm_num⟩
private theorem exists_386 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 386 :=
  ⟨26, 0, 5, by norm_num⟩
private theorem exists_387 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 387 :=
  ⟨27, 1, 2, by norm_num⟩
private theorem exists_388 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 388 :=
  ⟨26, 3, 1, by norm_num⟩
private theorem exists_389 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 389 :=
  ⟨10, 1, 15, by norm_num⟩
private theorem exists_390 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 390 :=
  ⟨27, 0, 3, by norm_num⟩
private theorem exists_391 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 391 :=
  ⟨5, 0, 16, by norm_num⟩
private theorem exists_392 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 392 :=
  ⟨24, 0, 8, by norm_num⟩
private theorem exists_393 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 393 :=
  ⟨23, 0, 9, by norm_num⟩
private theorem exists_394 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 394 :=
  ⟨27, 1, 3, by norm_num⟩
private theorem exists_395 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 395 :=
  ⟨25, 0, 7, by norm_num⟩
private theorem exists_396 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 396 :=
  ⟨11, 0, 15, by norm_num⟩
private theorem exists_397 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 397 :=
  ⟨6, 0, 16, by norm_num⟩
private theorem exists_398 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 398 :=
  ⟨22, 0, 10, by norm_num⟩
private theorem exists_399 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 399 :=
  ⟨25, 1, 7, by norm_num⟩
private theorem exists_400 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 400 :=
  ⟨27, 0, 4, by norm_num⟩
private theorem exists_401 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 401 :=
  ⟨6, 1, 16, by norm_num⟩
private theorem exists_402 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 402 :=
  ⟨26, 0, 6, by norm_num⟩
private theorem exists_403 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 403 :=
  ⟨15, 3, 13, by norm_num⟩
private theorem exists_404 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 404 :=
  ⟨7, 0, 16, by norm_num⟩
private theorem exists_405 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 405 :=
  ⟨24, 5, 2, by norm_num⟩
private theorem exists_406 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 406 :=
  ⟨28, 0, 0, by norm_num⟩
private theorem exists_407 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 407 :=
  ⟨28, 0, 1, by norm_num⟩
private theorem exists_408 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 408 :=
  ⟨12, 0, 15, by norm_num⟩
private theorem exists_409 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 409 :=
  ⟨23, 2, 9, by norm_num⟩
private theorem exists_410 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 410 :=
  ⟨28, 1, 0, by norm_num⟩
private theorem exists_411 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 411 :=
  ⟨28, 0, 2, by norm_num⟩
private theorem exists_412 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 412 :=
  ⟨8, 0, 16, by norm_num⟩
private theorem exists_413 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 413 :=
  ⟨27, 0, 5, by norm_num⟩
private theorem exists_414 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 414 :=
  ⟨22, 2, 10, by norm_num⟩
private theorem exists_415 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 415 :=
  ⟨28, 1, 2, by norm_num⟩
private theorem exists_416 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 416 :=
  ⟨8, 1, 16, by norm_num⟩
private theorem exists_417 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 417 :=
  ⟨25, 0, 8, by norm_num⟩
private theorem exists_418 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 418 :=
  ⟨28, 0, 3, by norm_num⟩
private theorem exists_419 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 419 :=
  ⟨27, 3, 2, by norm_num⟩
private theorem exists_420 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 420 :=
  ⟨20, 0, 12, by norm_num⟩
private theorem exists_421 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 421 :=
  ⟨26, 0, 7, by norm_num⟩
private theorem exists_422 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 422 :=
  ⟨28, 1, 3, by norm_num⟩
private theorem exists_423 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 423 :=
  ⟨16, 0, 14, by norm_num⟩
private theorem exists_424 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 424 :=
  ⟨20, 1, 12, by norm_num⟩
private theorem exists_425 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 425 :=
  ⟨0, 0, 17, by norm_num⟩
private theorem exists_426 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 426 :=
  ⟨1, 0, 17, by norm_num⟩
private theorem exists_427 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 427 :=
  ⟨16, 1, 14, by norm_num⟩
private theorem exists_428 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 428 :=
  ⟨28, 0, 4, by norm_num⟩
private theorem exists_429 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 429 :=
  ⟨27, 0, 6, by norm_num⟩
private theorem exists_430 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 430 :=
  ⟨1, 1, 17, by norm_num⟩
private theorem exists_431 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 431 :=
  ⟨10, 0, 16, by norm_num⟩
private theorem exists_432 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 432 :=
  ⟨28, 1, 4, by norm_num⟩
private theorem exists_433 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 433 :=
  ⟨27, 1, 6, by norm_num⟩
private theorem exists_434 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 434 :=
  ⟨28, 2, 3, by norm_num⟩
private theorem exists_435 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 435 :=
  ⟨29, 0, 0, by norm_num⟩
private theorem exists_436 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 436 :=
  ⟨29, 0, 1, by norm_num⟩
private theorem exists_437 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 437 :=
  ⟨19, 0, 13, by norm_num⟩
private theorem exists_438 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 438 :=
  ⟨26, 3, 6, by norm_num⟩
private theorem exists_439 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 439 :=
  ⟨29, 1, 0, by norm_num⟩
private theorem exists_440 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 440 :=
  ⟨29, 0, 2, by norm_num⟩
private theorem exists_441 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 441 :=
  ⟨28, 0, 5, by norm_num⟩
private theorem exists_442 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 442 :=
  ⟨25, 0, 9, by norm_num⟩
private theorem exists_443 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 443 :=
  ⟨26, 0, 8, by norm_num⟩
private theorem exists_444 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 444 :=
  ⟨29, 1, 2, by norm_num⟩
private theorem exists_445 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 445 :=
  ⟨24, 0, 10, by norm_num⟩
private theorem exists_446 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 446 :=
  ⟨6, 0, 17, by norm_num⟩
private theorem exists_447 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 447 :=
  ⟨29, 0, 3, by norm_num⟩
private theorem exists_448 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 448 :=
  ⟨27, 0, 7, by norm_num⟩
private theorem exists_449 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 449 :=
  ⟨24, 1, 10, by norm_num⟩
private theorem exists_450 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 450 :=
  ⟨15, 0, 15, by norm_num⟩
private theorem exists_451 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 451 :=
  ⟨29, 1, 3, by norm_num⟩
private theorem exists_452 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 452 :=
  ⟨23, 0, 11, by norm_num⟩
private theorem exists_453 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 453 :=
  ⟨7, 0, 17, by norm_num⟩
private theorem exists_454 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 454 :=
  ⟨12, 0, 16, by norm_num⟩
private theorem exists_455 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 455 :=
  ⟨5, 4, 16, by norm_num⟩
private theorem exists_456 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 456 :=
  ⟨23, 1, 11, by norm_num⟩
private theorem exists_457 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 457 :=
  ⟨29, 0, 4, by norm_num⟩
private theorem exists_458 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 458 :=
  ⟨18, 0, 14, by norm_num⟩
private theorem exists_459 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 459 :=
  ⟨26, 2, 8, by norm_num⟩
private theorem exists_460 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 460 :=
  ⟨11, 4, 15, by norm_num⟩
private theorem exists_461 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 461 :=
  ⟨8, 0, 17, by norm_num⟩
private theorem exists_462 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 462 :=
  ⟨18, 1, 14, by norm_num⟩
private theorem exists_463 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 463 :=
  ⟨22, 0, 12, by norm_num⟩
private theorem exists_464 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 464 :=
  ⟨27, 2, 7, by norm_num⟩
private theorem exists_465 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 465 :=
  ⟨30, 0, 0, by norm_num⟩
private theorem exists_466 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 466 :=
  ⟨30, 0, 1, by norm_num⟩
private theorem exists_467 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 467 :=
  ⟨13, 0, 16, by norm_num⟩
private theorem exists_468 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 468 :=
  ⟨26, 0, 9, by norm_num⟩
private theorem exists_469 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 469 :=
  ⟨30, 1, 0, by norm_num⟩
private theorem exists_470 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 470 :=
  ⟨30, 0, 2, by norm_num⟩
private theorem exists_471 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 471 :=
  ⟨13, 1, 16, by norm_num⟩
private theorem exists_472 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 472 :=
  ⟨26, 1, 9, by norm_num⟩
private theorem exists_473 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 473 :=
  ⟨29, 2, 4, by norm_num⟩
private theorem exists_474 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 474 :=
  ⟨30, 1, 2, by norm_num⟩
private theorem exists_475 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 475 :=
  ⟨28, 4, 2, by norm_num⟩
private theorem exists_476 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 476 :=
  ⟨28, 0, 7, by norm_num⟩
private theorem exists_477 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 477 :=
  ⟨30, 0, 3, by norm_num⟩
private theorem exists_478 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 478 :=
  ⟨21, 0, 13, by norm_num⟩
private theorem exists_479 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 479 :=
  ⟨22, 2, 12, by norm_num⟩
private theorem exists_480 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 480 :=
  ⟨10, 0, 17, by norm_num⟩
private theorem exists_481 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 481 :=
  ⟨14, 0, 16, by norm_num⟩
private theorem exists_482 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 482 :=
  ⟨21, 1, 13, by norm_num⟩
private theorem exists_483 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 483 :=
  ⟨17, 0, 15, by norm_num⟩
private theorem exists_484 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 484 :=
  ⟨10, 1, 17, by norm_num⟩
private theorem exists_485 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 485 :=
  ⟨14, 1, 16, by norm_num⟩
private theorem exists_486 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 486 :=
  ⟨29, 0, 6, by norm_num⟩
private theorem exists_487 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 487 :=
  ⟨30, 0, 4, by norm_num⟩
private theorem exists_488 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 488 :=
  ⟨23, 3, 11, by norm_num⟩
private theorem exists_489 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 489 :=
  ⟨7, 3, 17, by norm_num⟩
private theorem exists_490 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 490 :=
  ⟨29, 1, 6, by norm_num⟩
private theorem exists_491 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 491 :=
  ⟨11, 0, 17, by norm_num⟩
private theorem exists_492 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 492 :=
  ⟨5, 0, 18, by norm_num⟩
private theorem exists_493 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 493 :=
  ⟨30, 2, 3, by norm_num⟩
private theorem exists_494 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 494 :=
  ⟨21, 2, 13, by norm_num⟩
private theorem exists_495 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 495 :=
  ⟨27, 0, 9, by norm_num⟩
private theorem exists_496 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 496 :=
  ⟨31, 0, 0, by norm_num⟩
private theorem exists_497 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 497 :=
  ⟨31, 0, 1, by norm_num⟩
private theorem exists_498 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 498 :=
  ⟨28, 0, 8, by norm_num⟩
private theorem exists_499 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 499 :=
  ⟨27, 1, 9, by norm_num⟩
private theorem exists_500 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 500 :=
  ⟨30, 0, 5, by norm_num⟩
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem exists_block_391_410 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 410) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem exists_block_411_430 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 430) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
private theorem exists_block_431_450 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 450) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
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
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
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
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
private theorem exists_block_491_500 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 500) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500

private theorem exists_of_range (n : ℕ) (hn : 350 < n) (hN : n ≤ 500) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge n 391 with h391 | h391
  · exact exists_block_371_390 n h371 (Nat.lt_succ_iff.mp h391)
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact exists_block_391_410 n h391 (Nat.lt_succ_iff.mp h411)
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact exists_block_411_430 n h411 (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact exists_block_431_450 n h431 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n h451 (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491)
  exact exists_block_491_500 n h491 hN

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 500 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1
