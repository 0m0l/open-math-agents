import OMAReductions.R_oeis_a218825_R1
import Mathlib

/-
  Every n with 349 < n ≤ 499 is such that 2n-1 = p + 2q with p, q and p²+60q² prime.
  The leftover is the same claim for every n > 499.
-/

namespace OMA.R_oeis_a218825_R1_H2_R1

private theorem exists_350 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 350 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨617, 41, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 351 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨523, 89, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 352 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨557, 73, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 353 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨647, 29, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 354 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨661, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 355 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨587, 61, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 356 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨701, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 357 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 358 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨701, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 359 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨683, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 360 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 361 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨683, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 362 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨617, 53, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 363 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨719, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 364 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨653, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 365 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨691, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 366 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨673, 29, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 367 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨659, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 368 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 369 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨691, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 370 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨617, 61, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 371 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨719, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 372 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨739, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 373 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨739, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 374 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 375 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨743, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 376 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨677, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 377 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨743, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 378 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨733, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 379 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨719, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 380 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨673, 43, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 381 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨757, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 382 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨677, 43, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 383 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨739, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 384 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 29, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 385 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨383, 193, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 386 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨709, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 387 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 388 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 389 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨773, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 390 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 391 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨719, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 392 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨757, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 393 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨751, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 394 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨773, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 395 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨743, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 396 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨757, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 397 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨787, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 398 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨761, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 399 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨787, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 400 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨773, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 401 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨797, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 402 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 403 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨743, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 404 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨701, 53, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 405 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨787, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 406 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨773, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 407 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨787, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 408 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨809, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 409 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨811, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 410 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨757, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 411 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨811, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 412 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨761, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 413 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨811, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 414 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 29, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 415 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨503, 163, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 416 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨821, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 417 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨829, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 418 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨821, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 419 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨827, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 420 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨829, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 421 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨647, 97, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 422 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 423 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 424 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨773, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 425 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 426 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨769, 41, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 427 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨827, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 428 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨829, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 429 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨811, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 430 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨821, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 431 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 432 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨859, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 433 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨859, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 434 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨857, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 435 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨787, 41, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 436 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨677, 97, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 437 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 438 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨853, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 439 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨719, 79, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 440 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨857, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 441 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨859, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 442 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨461, 211, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 443 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 444 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨853, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 445 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨743, 73, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 446 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 447 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨887, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 448 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 449 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 29, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 450 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨877, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 451 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨887, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 452 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 453 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨883, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 454 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨821, 43, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 455 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨883, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 456 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨907, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 457 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨839, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 458 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨853, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 459 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨883, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 460 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨857, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 461 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨883, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 462 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨829, 47, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 463 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨911, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 464 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 465 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨919, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 466 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨857, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 467 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨887, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 468 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨829, 53, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 469 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨911, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 470 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨929, 5, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 471 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨919, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 472 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 473 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨941, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 474 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨941, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 475 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨887, 31, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 476 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 477 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 478 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 479 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨953, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 480 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨953, 3, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 481 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 7, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 482 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨937, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 483 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨919, 23, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 484 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 43, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 485 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 11, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 486 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨937, 17, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 487 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 13, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 488 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨971, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 489 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨859, 59, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 490 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨941, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 491 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨907, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 492 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨457, 263, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 493 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨947, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 494 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨881, 53, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 495 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨907, 41, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 496 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨953, 19, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 497 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨919, 37, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 498 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨991, 2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * 499 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  refine ⟨991, 3, by decide, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_350_369 (n : ℕ) (hlo : 350 ≤ n) (hhi : n ≤ 369) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
private theorem exists_block_370_389 (n : ℕ) (hlo : 370 ≤ n) (hhi : n ≤ 389) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
private theorem exists_block_390_409 (n : ℕ) (hlo : 390 ≤ n) (hhi : n ≤ 409) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
private theorem exists_block_410_429 (n : ℕ) (hlo : 410 ≤ n) (hhi : n ≤ 429) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
private theorem exists_block_430_449 (n : ℕ) (hlo : 430 ≤ n) (hhi : n ≤ 449) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
private theorem exists_block_450_469 (n : ℕ) (hlo : 450 ≤ n) (hhi : n ≤ 469) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_450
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
private theorem exists_block_470_489 (n : ℕ) (hlo : 470 ≤ n) (hhi : n ≤ 489) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_470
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
private theorem exists_block_490_499 (n : ℕ) (hlo : 490 ≤ n) (hhi : n ≤ 499) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499

private theorem exists_of_range (n : ℕ) (hn : 349 < n) (hN : n ≤ 499) (h8 : 8 < n) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  have hlo : 350 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 499 := hN
  rcases Nat.lt_or_ge n 370 with hcut370 | hcut370
  · exact exists_block_350_369 n hlo (Nat.lt_succ_iff.mp hcut370) h8
  rcases Nat.lt_or_ge n 390 with hcut390 | hcut390
  · exact exists_block_370_389 n hcut370 (Nat.lt_succ_iff.mp hcut390) h8
  rcases Nat.lt_or_ge n 410 with hcut410 | hcut410
  · exact exists_block_390_409 n hcut390 (Nat.lt_succ_iff.mp hcut410) h8
  rcases Nat.lt_or_ge n 430 with hcut430 | hcut430
  · exact exists_block_410_429 n hcut410 (Nat.lt_succ_iff.mp hcut430) h8
  rcases Nat.lt_or_ge n 450 with hcut450 | hcut450
  · exact exists_block_430_449 n hcut430 (Nat.lt_succ_iff.mp hcut450) h8
  rcases Nat.lt_or_ge n 470 with hcut470 | hcut470
  · exact exists_block_450_469 n hcut450 (Nat.lt_succ_iff.mp hcut470) h8
  rcases Nat.lt_or_ge n 490 with hcut490 | hcut490
  · exact exists_block_470_489 n hcut470 (Nat.lt_succ_iff.mp hcut490) h8
  exact exists_block_490_499 n hcut490 hhi h8

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → 349 < n → n ≤ 499 →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime (p ^ 2 + 60 * q ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → 499 < n →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime (p ^ 2 + 60 * q ^ 2)

theorem H1_holds : H1 := by
  intro n h8 hn hN
  exact exists_of_range n hn hN h8

theorem main : H1 → H2 → OMA.R_oeis_a218825_R1.H2 := by
  intro h1 h2 n h8 hn
  rcases Nat.lt_or_ge 499 n with h | h
  · exact h2 n h8 h
  · exact h1 n h8 hn h

end OMA.R_oeis_a218825_R1_H2_R1
