import OMAReductions.R_oeis_a275656_R1_H2_R1
import Mathlib

/-
  Every n with 351 ≤ n ≤ 500 satisfies oeis-a275656.R1.H2.R1.H2.
  The leftover is every n > 500.
-/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1

private theorem exists_351 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 351 :=
  ⟨0, 1, 5, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 352 :=
  ⟨2, 1, 2, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 353 :=
  ⟨0, 8, 12, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 354 :=
  ⟨0, 0, 8, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 355 :=
  ⟨0, 1, 8, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 356 :=
  ⟨0, 3, 11, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 357 :=
  ⟨0, 0, 10, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 358 :=
  ⟨0, 1, 10, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 359 :=
  ⟨0, 3, 5, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 360 :=
  ⟨1, 0, 5, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 361 :=
  ⟨0, 0, 6, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 362 :=
  ⟨0, 0, 0, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 363 :=
  ⟨0, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 364 :=
  ⟨0, 1, 1, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 365 :=
  ⟨0, 2, 6, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 366 :=
  ⟨0, 0, 2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 367 :=
  ⟨0, 1, 2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 368 :=
  ⟨1, 1, 3, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 369 :=
  ⟨1, 0, 1, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 370 :=
  ⟨0, 0, 12, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 371 :=
  ⟨0, 0, 3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 372 :=
  ⟨0, 1, 3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 373 :=
  ⟨0, 4, 10, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 374 :=
  ⟨0, 0, 7, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 375 :=
  ⟨0, 1, 7, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 376 :=
  ⟨1, 2, 5, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 377 :=
  ⟨0, 4, 6, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 378 :=
  ⟨0, 0, 4, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 379 :=
  ⟨0, 1, 4, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 380 :=
  ⟨0, 3, 3, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 381 :=
  ⟨1, 0, 2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 382 :=
  ⟨0, 2, 4, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 383 :=
  ⟨0, 3, 7, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 384 :=
  ⟨3, 0, 1, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 385 :=
  ⟨0, 8, 8, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 386 :=
  ⟨0, 4, 12, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 387 :=
  ⟨0, 0, 5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 388 :=
  ⟨0, 1, 5, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 389 :=
  ⟨0, 0, 8, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 390 :=
  ⟨0, 0, 10, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 391 :=
  ⟨0, 1, 10, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 392 :=
  ⟨1, 0, 4, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 393 :=
  ⟨0, 0, 14, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 394 :=
  ⟨0, 1, 14, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 395 :=
  ⟨0, 0, 13, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 396 :=
  ⟨0, 1, 13, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 397 :=
  ⟨0, 2, 14, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 398 :=
  ⟨0, 0, 6, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 399 :=
  ⟨0, 1, 6, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 400 :=
  ⟨1, 1, 7, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 401 :=
  ⟨0, 0, 0, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 402 :=
  ⟨0, 0, 1, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 403 :=
  ⟨0, 1, 1, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 404 :=
  ⟨0, 3, 13, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 405 :=
  ⟨0, 0, 2, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 406 :=
  ⟨0, 0, 9, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 407 :=
  ⟨0, 1, 9, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 408 :=
  ⟨1, 0, 1, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 409 :=
  ⟨0, 2, 2, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 410 :=
  ⟨0, 0, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 411 :=
  ⟨0, 0, 7, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 412 :=
  ⟨0, 1, 7, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 413 :=
  ⟨1, 1, 9, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 414 :=
  ⟨0, 2, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 415 :=
  ⟨0, 2, 7, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 416 :=
  ⟨2, 0, 0, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 417 :=
  ⟨0, 0, 4, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 418 :=
  ⟨0, 1, 4, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 419 :=
  ⟨0, 3, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 420 :=
  ⟨0, 3, 7, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 421 :=
  ⟨0, 2, 4, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 422 :=
  ⟨0, 0, 14, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 423 :=
  ⟨0, 1, 14, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 424 :=
  ⟨1, 1, 2, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 425 :=
  ⟨0, 0, 10, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 426 :=
  ⟨0, 0, 5, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 427 :=
  ⟨0, 1, 5, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 428 :=
  ⟨0, 9, 11, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 429 :=
  ⟨0, 2, 10, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 430 :=
  ⟨0, 2, 5, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 431 :=
  ⟨0, 3, 14, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 432 :=
  ⟨1, 1, 5, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 433 :=
  ⟨0, 4, 4, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 434 :=
  ⟨0, 0, 12, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 435 :=
  ⟨0, 1, 12, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 436 :=
  ⟨0, 5, 7, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 437 :=
  ⟨0, 0, 6, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 438 :=
  ⟨0, 1, 6, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 439 :=
  ⟨0, 7, 10, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 440 :=
  ⟨1, 0, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 441 :=
  ⟨0, 2, 6, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 442 :=
  ⟨0, 0, 0, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 443 :=
  ⟨0, 0, 1, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 444 :=
  ⟨0, 1, 1, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 445 :=
  ⟨1, 0, 0, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 446 :=
  ⟨0, 0, 2, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 447 :=
  ⟨0, 1, 2, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 448 :=
  ⟨2, 1, 1, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 449 :=
  ⟨1, 0, 1, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 450 :=
  ⟨0, 0, 7, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 451 :=
  ⟨0, 0, 3, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 452 :=
  ⟨0, 1, 3, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 453 :=
  ⟨0, 0, 14, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 454 :=
  ⟨0, 1, 14, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 455 :=
  ⟨0, 2, 3, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 456 :=
  ⟨1, 0, 7, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 457 :=
  ⟨0, 2, 14, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 458 :=
  ⟨0, 0, 4, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 459 :=
  ⟨0, 0, 13, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 460 :=
  ⟨0, 1, 13, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 461 :=
  ⟨0, 6, 10, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 462 :=
  ⟨0, 0, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 463 :=
  ⟨0, 1, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 464 :=
  ⟨1, 3, 5, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 465 :=
  ⟨0, 0, 8, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 466 :=
  ⟨0, 1, 8, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 467 :=
  ⟨0, 0, 5, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 468 :=
  ⟨0, 1, 5, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 469 :=
  ⟨0, 0, 12, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 470 :=
  ⟨0, 1, 12, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 471 :=
  ⟨0, 2, 5, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 472 :=
  ⟨1, 0, 6, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 473 :=
  ⟨0, 2, 12, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 474 :=
  ⟨0, 3, 8, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 475 :=
  ⟨0, 4, 13, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 476 :=
  ⟨0, 3, 5, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 477 :=
  ⟨1, 2, 2, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 478 :=
  ⟨0, 0, 6, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 479 :=
  ⟨0, 1, 6, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 480 :=
  ⟨2, 0, 2, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 481 :=
  ⟨0, 4, 8, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 482 :=
  ⟨0, 0, 9, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 483 :=
  ⟨0, 0, 11, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 484 :=
  ⟨0, 1, 11, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 485 :=
  ⟨0, 0, 0, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 486 :=
  ⟨0, 0, 1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 487 :=
  ⟨0, 1, 1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 488 :=
  ⟨1, 0, 0, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 489 :=
  ⟨0, 0, 2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 490 :=
  ⟨0, 1, 2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 491 :=
  ⟨0, 0, 7, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 492 :=
  ⟨0, 1, 7, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 493 :=
  ⟨0, 2, 2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 494 :=
  ⟨0, 0, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 495 :=
  ⟨0, 1, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 496 :=
  ⟨1, 1, 1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 497 :=
  ⟨1, 0, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 498 :=
  ⟨0, 2, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 499 :=
  ⟨0, 4, 11, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 500 :=
  ⟨0, 3, 7, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
  ∀ n : ℕ, 350 < n → n ≤ 500 → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h h0
  · exact h1 n hn h

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1
