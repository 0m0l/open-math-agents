import OMAReductions.R_oeis_a273432_R1_H4_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273432.R1.H4.R1.H1.R1 at b = 555 (cases in [406, 555]). -/

namespace OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1

private theorem ex_0_406 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 406 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 80, 6, by decide, by decide, by decide⟩
private theorem ex_0_407 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 407 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 50, by decide, by decide, by decide⟩
private theorem ex_0_408 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 408 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 34, by decide, by decide, by decide⟩
private theorem ex_0_409 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 409 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 42, by decide, by decide, by decide⟩
private theorem ex_0_410 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 410 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 2, by decide, by decide, by decide⟩
private theorem ex_0_411 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 411 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 81, 2, by decide, by decide, by decide⟩
private theorem ex_0_412 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 412 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 40, 50, by decide, by decide, by decide⟩
private theorem ex_0_413 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 413 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 28, 54, by decide, by decide, by decide⟩
private theorem ex_0_414 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 414 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 56, by decide, by decide, by decide⟩
private theorem ex_0_415 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 415 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 19, 56, by decide, by decide, by decide⟩
private theorem ex_0_416 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 416 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 56, 42, by decide, by decide, by decide⟩
private theorem ex_0_417 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 417 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 50, by decide, by decide, by decide⟩
private theorem ex_0_418 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 418 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 41, 50, by decide, by decide, by decide⟩
private theorem ex_0_419 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 419 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 56, by decide, by decide, by decide⟩
private theorem ex_0_420 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 420 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 58, by decide, by decide, by decide⟩
private theorem ex_0_421 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 421 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 58, by decide, by decide, by decide⟩
private theorem ex_0_422 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 422 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 10, by decide, by decide, by decide⟩
private theorem ex_0_423 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 423 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 58, by decide, by decide, by decide⟩
private theorem ex_0_424 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 424 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 54, by decide, by decide, by decide⟩
private theorem ex_0_425 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 425 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 58, by decide, by decide, by decide⟩
private theorem ex_0_426 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 426 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 58, by decide, by decide, by decide⟩
private theorem ex_0_427 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 427 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 71, 30, by decide, by decide, by decide⟩
private theorem ex_0_428 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 428 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 63, 38, by decide, by decide, by decide⟩
private theorem ex_0_429 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 429 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 58, by decide, by decide, by decide⟩
private theorem ex_0_430 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 430 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 79, 18, by decide, by decide, by decide⟩
private theorem ex_0_431 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 431 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 79, 18, by decide, by decide, by decide⟩
private theorem ex_0_432 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 432 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 54, by decide, by decide, by decide⟩
private theorem ex_0_433 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 433 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 50, by decide, by decide, by decide⟩
private theorem ex_0_434 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 434 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 58, by decide, by decide, by decide⟩
private theorem ex_0_435 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 435 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 15, 58, by decide, by decide, by decide⟩
private theorem ex_0_436 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 436 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 58, by decide, by decide, by decide⟩
private theorem ex_0_437 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 437 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 56, by decide, by decide, by decide⟩
private theorem ex_0_438 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 438 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 58, by decide, by decide, by decide⟩
private theorem ex_0_439 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 439 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 17, 58, by decide, by decide, by decide⟩
private theorem ex_0_440 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 440 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 80, 18, by decide, by decide, by decide⟩
private theorem ex_0_441 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 441 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 84, 2, by decide, by decide, by decide⟩
private theorem ex_0_442 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 442 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 67, 36, by decide, by decide, by decide⟩
private theorem ex_0_443 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 443 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 67, 36, by decide, by decide, by decide⟩
private theorem ex_0_444 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 444 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 56, by decide, by decide, by decide⟩
private theorem ex_0_445 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 445 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 73, 30, by decide, by decide, by decide⟩
private theorem ex_0_446 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 446 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 73, 30, by decide, by decide, by decide⟩
private theorem ex_0_447 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 447 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 20, 58, by decide, by decide, by decide⟩
private theorem ex_0_448 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 448 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 83, 12, by decide, by decide, by decide⟩
private theorem ex_0_449 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 449 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 28, by decide, by decide, by decide⟩
private theorem ex_0_450 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 450 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 60, by decide, by decide, by decide⟩
private theorem ex_0_451 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 451 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 60, by decide, by decide, by decide⟩
private theorem ex_0_452 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 452 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 6, 60, by decide, by decide, by decide⟩
private theorem ex_0_453 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 453 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 23, 58, by decide, by decide, by decide⟩
private theorem ex_0_454 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 454 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 23, 58, by decide, by decide, by decide⟩
private theorem ex_0_455 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 455 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 84, 10, by decide, by decide, by decide⟩
private theorem ex_0_456 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 456 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 58, by decide, by decide, by decide⟩
private theorem ex_0_457 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 457 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 60, by decide, by decide, by decide⟩
private theorem ex_0_458 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 458 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 11, 60, by decide, by decide, by decide⟩
private theorem ex_0_459 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 459 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 25, 58, by decide, by decide, by decide⟩
private theorem ex_0_460 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 460 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 60, by decide, by decide, by decide⟩
private theorem ex_0_461 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 461 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 13, 60, by decide, by decide, by decide⟩
private theorem ex_0_462 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 462 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 50, by decide, by decide, by decide⟩
private theorem ex_0_463 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 463 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 53, 48, by decide, by decide, by decide⟩
private theorem ex_0_464 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 464 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 52, by decide, by decide, by decide⟩
private theorem ex_0_465 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 465 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 84, 14, by decide, by decide, by decide⟩
private theorem ex_0_466 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 466 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 40, 54, by decide, by decide, by decide⟩
private theorem ex_0_467 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 467 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 57, 46, by decide, by decide, by decide⟩
private theorem ex_0_468 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 468 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 56, by decide, by decide, by decide⟩
private theorem ex_0_469 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 469 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 54, by decide, by decide, by decide⟩
private theorem ex_0_470 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 470 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 81, 22, by decide, by decide, by decide⟩
private theorem ex_0_471 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 471 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 81, 22, by decide, by decide, by decide⟩
private theorem ex_0_472 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 472 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 60, by decide, by decide, by decide⟩
private theorem ex_0_473 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 473 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 2, by decide, by decide, by decide⟩
private theorem ex_0_474 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 474 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 61, 44, by decide, by decide, by decide⟩
private theorem ex_0_475 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 475 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 61, 44, by decide, by decide, by decide⟩
private theorem ex_0_476 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 476 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 64, 42, by decide, by decide, by decide⟩
private theorem ex_0_477 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 477 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 60, by decide, by decide, by decide⟩
private theorem ex_0_478 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 478 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 78, 28, by decide, by decide, by decide⟩
private theorem ex_0_479 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 479 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 32, by decide, by decide, by decide⟩
private theorem ex_0_480 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 480 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 62, by decide, by decide, by decide⟩
private theorem ex_0_481 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 481 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 62, by decide, by decide, by decide⟩
private theorem ex_0_482 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 482 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 38, 56, by decide, by decide, by decide⟩
private theorem ex_0_483 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 483 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 62, by decide, by decide, by decide⟩
private theorem ex_0_484 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 484 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 42, by decide, by decide, by decide⟩
private theorem ex_0_485 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 485 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 62, by decide, by decide, by decide⟩
private theorem ex_0_486 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 486 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 62, by decide, by decide, by decide⟩
private theorem ex_0_487 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 487 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 44, 54, by decide, by decide, by decide⟩
private theorem ex_0_488 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 488 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 58, by decide, by decide, by decide⟩
private theorem ex_0_489 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 489 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 12, 62, by decide, by decide, by decide⟩
private theorem ex_0_490 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 490 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 88, 6, by decide, by decide, by decide⟩
private theorem ex_0_491 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 491 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 12, 62, by decide, by decide, by decide⟩
private theorem ex_0_492 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 492 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 26, 60, by decide, by decide, by decide⟩
private theorem ex_0_493 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 493 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 63, 44, by decide, by decide, by decide⟩
private theorem ex_0_494 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 494 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 15, 62, by decide, by decide, by decide⟩
private theorem ex_0_495 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 495 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 27, 60, by decide, by decide, by decide⟩
private theorem ex_0_496 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 496 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 16, 62, by decide, by decide, by decide⟩
private theorem ex_0_497 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 497 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 69, 40, by decide, by decide, by decide⟩
private theorem ex_0_498 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 498 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 17, 62, by decide, by decide, by decide⟩
private theorem ex_0_499 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 499 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 89, 6, by decide, by decide, by decide⟩
private theorem ex_0_500 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 500 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 52, by decide, by decide, by decide⟩
private theorem ex_0_501 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 501 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 50, by decide, by decide, by decide⟩
private theorem ex_0_502 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 502 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 29, 60, by decide, by decide, by decide⟩
private theorem ex_0_503 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 503 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 29, 60, by decide, by decide, by decide⟩
private theorem ex_0_504 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 504 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 72, 38, by decide, by decide, by decide⟩
private theorem ex_0_505 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 505 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 59, 48, by decide, by decide, by decide⟩
private theorem ex_0_506 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 506 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 30, 60, by decide, by decide, by decide⟩
private theorem ex_0_507 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 507 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 43, 56, by decide, by decide, by decide⟩
private theorem ex_0_508 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 508 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 48, 54, by decide, by decide, by decide⟩
private theorem ex_0_509 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 509 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 68, 42, by decide, by decide, by decide⟩
private theorem ex_0_510 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 510 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 48, 54, by decide, by decide, by decide⟩
private theorem ex_0_511 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 511 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 68, 42, by decide, by decide, by decide⟩
private theorem ex_0_512 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 512 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 3, 64, by decide, by decide, by decide⟩
private theorem ex_0_513 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 513 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 5, 64, by decide, by decide, by decide⟩
private theorem ex_0_514 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 514 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 49, 54, by decide, by decide, by decide⟩
private theorem ex_0_515 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 515 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 39, 58, by decide, by decide, by decide⟩
private theorem ex_0_516 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 516 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 24, 62, by decide, by decide, by decide⟩
private theorem ex_0_517 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 517 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 91, 0, by decide, by decide, by decide⟩
private theorem ex_0_518 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 518 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 45, 56, by decide, by decide, by decide⟩
private theorem ex_0_519 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 519 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 11, 64, by decide, by decide, by decide⟩
private theorem ex_0_520 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 520 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 61, 48, by decide, by decide, by decide⟩
private theorem ex_0_521 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 521 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 61, 48, by decide, by decide, by decide⟩
private theorem ex_0_522 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 522 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 13, 64, by decide, by decide, by decide⟩
private theorem ex_0_523 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 523 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 85, 24, by decide, by decide, by decide⟩
private theorem ex_0_524 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 524 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 88, 18, by decide, by decide, by decide⟩
private theorem ex_0_525 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 525 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 41, 58, by decide, by decide, by decide⟩
private theorem ex_0_526 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 526 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 35, 60, by decide, by decide, by decide⟩
private theorem ex_0_527 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 527 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 35, 60, by decide, by decide, by decide⟩
private theorem ex_0_528 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 528 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 65, 46, by decide, by decide, by decide⟩
private theorem ex_0_529 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 529 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 28, 62, by decide, by decide, by decide⟩
private theorem ex_0_530 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 530 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨13, 51, 54, by decide, by decide, by decide⟩
private theorem ex_0_531 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 531 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 28, 62, by decide, by decide, by decide⟩
private theorem ex_0_532 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 532 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 77, 36, by decide, by decide, by decide⟩
private theorem ex_0_533 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 533 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 87, 22, by decide, by decide, by decide⟩
private theorem ex_0_534 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 534 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 19, 64, by decide, by decide, by decide⟩
private theorem ex_0_535 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 535 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 37, 60, by decide, by decide, by decide⟩
private theorem ex_0_536 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 536 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 37, 60, by decide, by decide, by decide⟩
private theorem ex_0_537 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 537 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 60, 50, by decide, by decide, by decide⟩
private theorem ex_0_538 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 538 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 90, 16, by decide, by decide, by decide⟩
private theorem ex_0_539 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 539 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 21, 64, by decide, by decide, by decide⟩
private theorem ex_0_540 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 540 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 31, 62, by decide, by decide, by decide⟩
private theorem ex_0_541 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 541 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 44, 58, by decide, by decide, by decide⟩
private theorem ex_0_542 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 542 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 93, 4, by decide, by decide, by decide⟩
private theorem ex_0_543 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 543 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 93, 4, by decide, by decide, by decide⟩
private theorem ex_0_544 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 544 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 1, 66, by decide, by decide, by decide⟩
private theorem ex_0_545 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 545 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 4, 66, by decide, by decide, by decide⟩
private theorem ex_0_546 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 546 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 32, 62, by decide, by decide, by decide⟩
private theorem ex_0_547 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 547 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 7, 66, by decide, by decide, by decide⟩
private theorem ex_0_548 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 548 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 33, 62, by decide, by decide, by decide⟩
private theorem ex_0_549 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 549 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 9, 66, by decide, by decide, by decide⟩
private theorem ex_0_550 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 550 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨7, 9, 66, by decide, by decide, by decide⟩
private theorem ex_0_551 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 551 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 75, 40, by decide, by decide, by decide⟩
private theorem ex_0_552 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 552 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 94, 0, by decide, by decide, by decide⟩
private theorem ex_0_553 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 553 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 55, 54, by decide, by decide, by decide⟩
private theorem ex_0_554 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 554 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 51, 56, by decide, by decide, by decide⟩
private theorem ex_0_555 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * 555 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨1, 59, 52, by decide, by decide, by decide⟩

private theorem blk_0_406_430 (b : ℕ) (hlo : 406 ≤ b) (hhi : b ≤ 430) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_406
  · exact ex_0_407
  · exact ex_0_408
  · exact ex_0_409
  · exact ex_0_410
  · exact ex_0_411
  · exact ex_0_412
  · exact ex_0_413
  · exact ex_0_414
  · exact ex_0_415
  · exact ex_0_416
  · exact ex_0_417
  · exact ex_0_418
  · exact ex_0_419
  · exact ex_0_420
  · exact ex_0_421
  · exact ex_0_422
  · exact ex_0_423
  · exact ex_0_424
  · exact ex_0_425
  · exact ex_0_426
  · exact ex_0_427
  · exact ex_0_428
  · exact ex_0_429
  · exact ex_0_430
private theorem blk_0_431_455 (b : ℕ) (hlo : 431 ≤ b) (hhi : b ≤ 455) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_431
  · exact ex_0_432
  · exact ex_0_433
  · exact ex_0_434
  · exact ex_0_435
  · exact ex_0_436
  · exact ex_0_437
  · exact ex_0_438
  · exact ex_0_439
  · exact ex_0_440
  · exact ex_0_441
  · exact ex_0_442
  · exact ex_0_443
  · exact ex_0_444
  · exact ex_0_445
  · exact ex_0_446
  · exact ex_0_447
  · exact ex_0_448
  · exact ex_0_449
  · exact ex_0_450
  · exact ex_0_451
  · exact ex_0_452
  · exact ex_0_453
  · exact ex_0_454
  · exact ex_0_455
private theorem blk_0_456_480 (b : ℕ) (hlo : 456 ≤ b) (hhi : b ≤ 480) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_456
  · exact ex_0_457
  · exact ex_0_458
  · exact ex_0_459
  · exact ex_0_460
  · exact ex_0_461
  · exact ex_0_462
  · exact ex_0_463
  · exact ex_0_464
  · exact ex_0_465
  · exact ex_0_466
  · exact ex_0_467
  · exact ex_0_468
  · exact ex_0_469
  · exact ex_0_470
  · exact ex_0_471
  · exact ex_0_472
  · exact ex_0_473
  · exact ex_0_474
  · exact ex_0_475
  · exact ex_0_476
  · exact ex_0_477
  · exact ex_0_478
  · exact ex_0_479
  · exact ex_0_480
private theorem blk_0_481_505 (b : ℕ) (hlo : 481 ≤ b) (hhi : b ≤ 505) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_481
  · exact ex_0_482
  · exact ex_0_483
  · exact ex_0_484
  · exact ex_0_485
  · exact ex_0_486
  · exact ex_0_487
  · exact ex_0_488
  · exact ex_0_489
  · exact ex_0_490
  · exact ex_0_491
  · exact ex_0_492
  · exact ex_0_493
  · exact ex_0_494
  · exact ex_0_495
  · exact ex_0_496
  · exact ex_0_497
  · exact ex_0_498
  · exact ex_0_499
  · exact ex_0_500
  · exact ex_0_501
  · exact ex_0_502
  · exact ex_0_503
  · exact ex_0_504
  · exact ex_0_505
private theorem blk_0_506_530 (b : ℕ) (hlo : 506 ≤ b) (hhi : b ≤ 530) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_506
  · exact ex_0_507
  · exact ex_0_508
  · exact ex_0_509
  · exact ex_0_510
  · exact ex_0_511
  · exact ex_0_512
  · exact ex_0_513
  · exact ex_0_514
  · exact ex_0_515
  · exact ex_0_516
  · exact ex_0_517
  · exact ex_0_518
  · exact ex_0_519
  · exact ex_0_520
  · exact ex_0_521
  · exact ex_0_522
  · exact ex_0_523
  · exact ex_0_524
  · exact ex_0_525
  · exact ex_0_526
  · exact ex_0_527
  · exact ex_0_528
  · exact ex_0_529
  · exact ex_0_530
private theorem blk_0_531_555 (b : ℕ) (hlo : 531 ≤ b) (hhi : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_0_531
  · exact ex_0_532
  · exact ex_0_533
  · exact ex_0_534
  · exact ex_0_535
  · exact ex_0_536
  · exact ex_0_537
  · exact ex_0_538
  · exact ex_0_539
  · exact ex_0_540
  · exact ex_0_541
  · exact ex_0_542
  · exact ex_0_543
  · exact ex_0_544
  · exact ex_0_545
  · exact ex_0_546
  · exact ex_0_547
  · exact ex_0_548
  · exact ex_0_549
  · exact ex_0_550
  · exact ex_0_551
  · exact ex_0_552
  · exact ex_0_553
  · exact ex_0_554
  · exact ex_0_555

private theorem rng_0 (b : ℕ) (hlo : 406 ≤ b) (hN : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 431 with h431 | h431
  · exact blk_0_406_430 b hlo (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge b 456 with h456 | h456
  · exact blk_0_431_455 b h431 (Nat.lt_succ_iff.mp h456)
  rcases Nat.lt_or_ge b 481 with h481 | h481
  · exact blk_0_456_480 b h456 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge b 506 with h506 | h506
  · exact blk_0_481_505 b h481 (Nat.lt_succ_iff.mp h506)
  rcases Nat.lt_or_ge b 531 with h531 | h531
  · exact blk_0_506_530 b h506 (Nat.lt_succ_iff.mp h531)
  exact blk_0_531_555 b h531 hN

private theorem ex_1_406 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 406 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 113, by decide, by decide, by decide⟩
private theorem ex_1_407 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 407 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 111, by decide, by decide, by decide⟩
private theorem ex_1_408 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 408 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 95, by decide, by decide, by decide⟩
private theorem ex_1_409 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 409 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 113, by decide, by decide, by decide⟩
private theorem ex_1_410 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 410 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 102, 89, by decide, by decide, by decide⟩
private theorem ex_1_411 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 411 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 162, 7, by decide, by decide, by decide⟩
private theorem ex_1_412 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 412 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 111, by decide, by decide, by decide⟩
private theorem ex_1_413 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 413 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 115, by decide, by decide, by decide⟩
private theorem ex_1_414 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 414 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 73, by decide, by decide, by decide⟩
private theorem ex_1_415 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 415 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 115, by decide, by decide, by decide⟩
private theorem ex_1_416 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 416 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 57, by decide, by decide, by decide⟩
private theorem ex_1_417 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 417 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 34, 113, by decide, by decide, by decide⟩
private theorem ex_1_418 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 418 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 144, 55, by decide, by decide, by decide⟩
private theorem ex_1_419 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 419 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 20, 115, by decide, by decide, by decide⟩
private theorem ex_1_420 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 420 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 90, 97, by decide, by decide, by decide⟩
private theorem ex_1_421 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 421 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 113, by decide, by decide, by decide⟩
private theorem ex_1_422 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 422 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 81, by decide, by decide, by decide⟩
private theorem ex_1_423 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 423 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 148, 51, by decide, by decide, by decide⟩
private theorem ex_1_424 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 424 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 50, 111, by decide, by decide, by decide⟩
private theorem ex_1_425 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 425 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 87, by decide, by decide, by decide⟩
private theorem ex_1_426 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 426 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 113, by decide, by decide, by decide⟩
private theorem ex_1_427 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 427 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 122, 79, by decide, by decide, by decide⟩
private theorem ex_1_428 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 428 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 52, 111, by decide, by decide, by decide⟩
private theorem ex_1_429 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 429 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 138, 65, by decide, by decide, by decide⟩
private theorem ex_1_430 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 430 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 111, by decide, by decide, by decide⟩
private theorem ex_1_431 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 431 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 80, 103, by decide, by decide, by decide⟩
private theorem ex_1_432 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 432 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 112, 87, by decide, by decide, by decide⟩
private theorem ex_1_433 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 433 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 36, 115, by decide, by decide, by decide⟩
private theorem ex_1_434 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 434 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 146, 57, by decide, by decide, by decide⟩
private theorem ex_1_435 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 435 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 166, 9, by decide, by decide, by decide⟩
private theorem ex_1_436 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 436 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 103, by decide, by decide, by decide⟩
private theorem ex_1_437 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 437 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 111, by decide, by decide, by decide⟩
private theorem ex_1_438 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 438 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 92, 99, by decide, by decide, by decide⟩
private theorem ex_1_439 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 439 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 105, by decide, by decide, by decide⟩
private theorem ex_1_440 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 440 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 162, 31, by decide, by decide, by decide⟩
private theorem ex_1_441 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 441 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 120, 83, by decide, by decide, by decide⟩
private theorem ex_1_442 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 442 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 119, by decide, by decide, by decide⟩
private theorem ex_1_443 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 443 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 8, 119, by decide, by decide, by decide⟩
private theorem ex_1_444 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 444 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 113, by decide, by decide, by decide⟩
private theorem ex_1_445 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 445 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 119, by decide, by decide, by decide⟩
private theorem ex_1_446 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 446 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 16, 119, by decide, by decide, by decide⟩
private theorem ex_1_447 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 447 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 119, by decide, by decide, by decide⟩
private theorem ex_1_448 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 448 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 150, 55, by decide, by decide, by decide⟩
private theorem ex_1_449 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 449 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 82, 105, by decide, by decide, by decide⟩
private theorem ex_1_450 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 450 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 89, by decide, by decide, by decide⟩
private theorem ex_1_451 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 451 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 58, 113, by decide, by decide, by decide⟩
private theorem ex_1_452 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 452 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 88, 103, by decide, by decide, by decide⟩
private theorem ex_1_453 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 453 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 119, by decide, by decide, by decide⟩
private theorem ex_1_454 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 454 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 118, 87, by decide, by decide, by decide⟩
private theorem ex_1_455 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 455 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 52, 115, by decide, by decide, by decide⟩
private theorem ex_1_456 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 456 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 119, by decide, by decide, by decide⟩
private theorem ex_1_457 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 457 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 2, 121, by decide, by decide, by decide⟩
private theorem ex_1_458 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 458 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 170, 15, by decide, by decide, by decide⟩
private theorem ex_1_459 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 459 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 10, 121, by decide, by decide, by decide⟩
private theorem ex_1_460 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 460 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 14, 121, by decide, by decide, by decide⟩
private theorem ex_1_461 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 461 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 70, 111, by decide, by decide, by decide⟩
private theorem ex_1_462 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 462 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 18, 121, by decide, by decide, by decide⟩
private theorem ex_1_463 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 463 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 56, 115, by decide, by decide, by decide⟩
private theorem ex_1_464 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 464 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 166, 33, by decide, by decide, by decide⟩
private theorem ex_1_465 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 465 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 88, 105, by decide, by decide, by decide⟩
private theorem ex_1_466 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 466 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 24, 121, by decide, by decide, by decide⟩
private theorem ex_1_467 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 467 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 40, 119, by decide, by decide, by decide⟩
private theorem ex_1_468 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 468 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 26, 121, by decide, by decide, by decide⟩
private theorem ex_1_469 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 469 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 103, by decide, by decide, by decide⟩
private theorem ex_1_470 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 470 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 111, by decide, by decide, by decide⟩
private theorem ex_1_471 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 471 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 30, 121, by decide, by decide, by decide⟩
private theorem ex_1_472 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 472 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 71, by decide, by decide, by decide⟩
private theorem ex_1_473 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 473 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 32, 121, by decide, by decide, by decide⟩
private theorem ex_1_474 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 474 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 174, 7, by decide, by decide, by decide⟩
private theorem ex_1_475 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 475 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 34, 121, by decide, by decide, by decide⟩
private theorem ex_1_476 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 476 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 76, 111, by decide, by decide, by decide⟩
private theorem ex_1_477 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 477 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 108, 97, by decide, by decide, by decide⟩
private theorem ex_1_478 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 478 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 119, by decide, by decide, by decide⟩
private theorem ex_1_479 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 479 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 162, 47, by decide, by decide, by decide⟩
private theorem ex_1_480 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 480 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 116, 93, by decide, by decide, by decide⟩
private theorem ex_1_481 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 481 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 119, by decide, by decide, by decide⟩
private theorem ex_1_482 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 482 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 94, 105, by decide, by decide, by decide⟩
private theorem ex_1_483 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 483 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 150, 65, by decide, by decide, by decide⟩
private theorem ex_1_484 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 484 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 74, 113, by decide, by decide, by decide⟩
private theorem ex_1_485 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 485 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 134, 81, by decide, by decide, by decide⟩
private theorem ex_1_486 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 486 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 176, 9, by decide, by decide, by decide⟩
private theorem ex_1_487 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 487 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 132, 83, by decide, by decide, by decide⟩
private theorem ex_1_488 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 488 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 125, by decide, by decide, by decide⟩
private theorem ex_1_489 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 489 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 174, 23, by decide, by decide, by decide⟩
private theorem ex_1_490 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 490 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 46, 121, by decide, by decide, by decide⟩
private theorem ex_1_491 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 491 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 158, 57, by decide, by decide, by decide⟩
private theorem ex_1_492 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 492 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 138, 79, by decide, by decide, by decide⟩
private theorem ex_1_493 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 493 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 48, 121, by decide, by decide, by decide⟩
private theorem ex_1_494 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 494 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 98, 105, by decide, by decide, by decide⟩
private theorem ex_1_495 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 495 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 126, 89, by decide, by decide, by decide⟩
private theorem ex_1_496 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 496 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 50, 121, by decide, by decide, by decide⟩
private theorem ex_1_497 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 497 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 178, 9, by decide, by decide, by decide⟩
private theorem ex_1_498 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 498 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 24, 125, by decide, by decide, by decide⟩
private theorem ex_1_499 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 499 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 118, 95, by decide, by decide, by decide⟩
private theorem ex_1_500 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 500 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 86, 111, by decide, by decide, by decide⟩
private theorem ex_1_501 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 501 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 160, 57, by decide, by decide, by decide⟩
private theorem ex_1_502 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 502 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 62, 119, by decide, by decide, by decide⟩
private theorem ex_1_503 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 503 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 76, 115, by decide, by decide, by decide⟩
private theorem ex_1_504 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 504 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 127, by decide, by decide, by decide⟩
private theorem ex_1_505 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 505 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 127, by decide, by decide, by decide⟩
private theorem ex_1_506 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 506 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 56, 121, by decide, by decide, by decide⟩
private theorem ex_1_507 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 507 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 14, 127, by decide, by decide, by decide⟩
private theorem ex_1_508 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 508 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 36, 125, by decide, by decide, by decide⟩
private theorem ex_1_509 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 509 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 18, 127, by decide, by decide, by decide⟩
private theorem ex_1_510 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 510 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 119, by decide, by decide, by decide⟩
private theorem ex_1_511 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 511 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 127, by decide, by decide, by decide⟩
private theorem ex_1_512 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 512 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 140, 81, by decide, by decide, by decide⟩
private theorem ex_1_513 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 513 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 104, 105, by decide, by decide, by decide⟩
private theorem ex_1_514 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 514 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 127, by decide, by decide, by decide⟩
private theorem ex_1_515 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 515 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨28, 180, 13, by decide, by decide, by decide⟩
private theorem ex_1_516 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 516 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 116, 99, by decide, by decide, by decide⟩
private theorem ex_1_517 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 517 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 62, 121, by decide, by decide, by decide⟩
private theorem ex_1_518 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 518 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 44, 125, by decide, by decide, by decide⟩
private theorem ex_1_519 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 519 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 70, 119, by decide, by decide, by decide⟩
private theorem ex_1_520 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 520 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 6, 129, by decide, by decide, by decide⟩
private theorem ex_1_521 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 521 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 10, 129, by decide, by decide, by decide⟩
private theorem ex_1_522 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 522 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 34, 127, by decide, by decide, by decide⟩
private theorem ex_1_523 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 523 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 72, 119, by decide, by decide, by decide⟩
private theorem ex_1_524 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 524 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 182, 15, by decide, by decide, by decide⟩
private theorem ex_1_525 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 525 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 66, 121, by decide, by decide, by decide⟩
private theorem ex_1_526 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 526 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 127, by decide, by decide, by decide⟩
private theorem ex_1_527 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 527 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 22, 129, by decide, by decide, by decide⟩
private theorem ex_1_528 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 528 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 74, 119, by decide, by decide, by decide⟩
private theorem ex_1_529 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 529 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨10, 178, 33, by decide, by decide, by decide⟩
private theorem ex_1_530 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 530 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 26, 129, by decide, by decide, by decide⟩
private theorem ex_1_531 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 531 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 127, by decide, by decide, by decide⟩
private theorem ex_1_532 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 532 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 180, 29, by decide, by decide, by decide⟩
private theorem ex_1_533 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 533 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 110, 105, by decide, by decide, by decide⟩
private theorem ex_1_534 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 534 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 114, 103, by decide, by decide, by decide⟩
private theorem ex_1_535 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 535 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 168, 55, by decide, by decide, by decide⟩
private theorem ex_1_536 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 536 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 4, 131, by decide, by decide, by decide⟩
private theorem ex_1_537 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 537 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 119, by decide, by decide, by decide⟩
private theorem ex_1_538 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 538 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 12, 131, by decide, by decide, by decide⟩
private theorem ex_1_539 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 539 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 46, 127, by decide, by decide, by decide⟩
private theorem ex_1_540 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 540 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 186, 1, by decide, by decide, by decide⟩
private theorem ex_1_541 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 541 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 16, 131, by decide, by decide, by decide⟩
private theorem ex_1_542 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 542 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 38, 129, by decide, by decide, by decide⟩
private theorem ex_1_543 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 543 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 172, 51, by decide, by decide, by decide⟩
private theorem ex_1_544 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 544 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 60, 125, by decide, by decide, by decide⟩
private theorem ex_1_545 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 545 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 92, 115, by decide, by decide, by decide⟩
private theorem ex_1_546 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 546 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 150, 79, by decide, by decide, by decide⟩
private theorem ex_1_547 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 547 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 42, 129, by decide, by decide, by decide⟩
private theorem ex_1_548 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 548 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 28, 131, by decide, by decide, by decide⟩
private theorem ex_1_549 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 549 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 54, 127, by decide, by decide, by decide⟩
private theorem ex_1_550 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 550 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨22, 174, 49, by decide, by decide, by decide⟩
private theorem ex_1_551 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 551 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 142, 87, by decide, by decide, by decide⟩
private theorem ex_1_552 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 552 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 78, 121, by decide, by decide, by decide⟩
private theorem ex_1_553 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 553 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨4, 108, 109, by decide, by decide, by decide⟩
private theorem ex_1_554 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 554 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨2, 166, 63, by decide, by decide, by decide⟩
private theorem ex_1_555 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * 555 + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := ⟨16, 132, 95, by decide, by decide, by decide⟩

private theorem blk_1_406_430 (b : ℕ) (hlo : 406 ≤ b) (hhi : b ≤ 430) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_406
  · exact ex_1_407
  · exact ex_1_408
  · exact ex_1_409
  · exact ex_1_410
  · exact ex_1_411
  · exact ex_1_412
  · exact ex_1_413
  · exact ex_1_414
  · exact ex_1_415
  · exact ex_1_416
  · exact ex_1_417
  · exact ex_1_418
  · exact ex_1_419
  · exact ex_1_420
  · exact ex_1_421
  · exact ex_1_422
  · exact ex_1_423
  · exact ex_1_424
  · exact ex_1_425
  · exact ex_1_426
  · exact ex_1_427
  · exact ex_1_428
  · exact ex_1_429
  · exact ex_1_430
private theorem blk_1_431_455 (b : ℕ) (hlo : 431 ≤ b) (hhi : b ≤ 455) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_431
  · exact ex_1_432
  · exact ex_1_433
  · exact ex_1_434
  · exact ex_1_435
  · exact ex_1_436
  · exact ex_1_437
  · exact ex_1_438
  · exact ex_1_439
  · exact ex_1_440
  · exact ex_1_441
  · exact ex_1_442
  · exact ex_1_443
  · exact ex_1_444
  · exact ex_1_445
  · exact ex_1_446
  · exact ex_1_447
  · exact ex_1_448
  · exact ex_1_449
  · exact ex_1_450
  · exact ex_1_451
  · exact ex_1_452
  · exact ex_1_453
  · exact ex_1_454
  · exact ex_1_455
private theorem blk_1_456_480 (b : ℕ) (hlo : 456 ≤ b) (hhi : b ≤ 480) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_456
  · exact ex_1_457
  · exact ex_1_458
  · exact ex_1_459
  · exact ex_1_460
  · exact ex_1_461
  · exact ex_1_462
  · exact ex_1_463
  · exact ex_1_464
  · exact ex_1_465
  · exact ex_1_466
  · exact ex_1_467
  · exact ex_1_468
  · exact ex_1_469
  · exact ex_1_470
  · exact ex_1_471
  · exact ex_1_472
  · exact ex_1_473
  · exact ex_1_474
  · exact ex_1_475
  · exact ex_1_476
  · exact ex_1_477
  · exact ex_1_478
  · exact ex_1_479
  · exact ex_1_480
private theorem blk_1_481_505 (b : ℕ) (hlo : 481 ≤ b) (hhi : b ≤ 505) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_481
  · exact ex_1_482
  · exact ex_1_483
  · exact ex_1_484
  · exact ex_1_485
  · exact ex_1_486
  · exact ex_1_487
  · exact ex_1_488
  · exact ex_1_489
  · exact ex_1_490
  · exact ex_1_491
  · exact ex_1_492
  · exact ex_1_493
  · exact ex_1_494
  · exact ex_1_495
  · exact ex_1_496
  · exact ex_1_497
  · exact ex_1_498
  · exact ex_1_499
  · exact ex_1_500
  · exact ex_1_501
  · exact ex_1_502
  · exact ex_1_503
  · exact ex_1_504
  · exact ex_1_505
private theorem blk_1_506_530 (b : ℕ) (hlo : 506 ≤ b) (hhi : b ≤ 530) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_506
  · exact ex_1_507
  · exact ex_1_508
  · exact ex_1_509
  · exact ex_1_510
  · exact ex_1_511
  · exact ex_1_512
  · exact ex_1_513
  · exact ex_1_514
  · exact ex_1_515
  · exact ex_1_516
  · exact ex_1_517
  · exact ex_1_518
  · exact ex_1_519
  · exact ex_1_520
  · exact ex_1_521
  · exact ex_1_522
  · exact ex_1_523
  · exact ex_1_524
  · exact ex_1_525
  · exact ex_1_526
  · exact ex_1_527
  · exact ex_1_528
  · exact ex_1_529
  · exact ex_1_530
private theorem blk_1_531_555 (b : ℕ) (hlo : 531 ≤ b) (hhi : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  interval_cases b
  · exact ex_1_531
  · exact ex_1_532
  · exact ex_1_533
  · exact ex_1_534
  · exact ex_1_535
  · exact ex_1_536
  · exact ex_1_537
  · exact ex_1_538
  · exact ex_1_539
  · exact ex_1_540
  · exact ex_1_541
  · exact ex_1_542
  · exact ex_1_543
  · exact ex_1_544
  · exact ex_1_545
  · exact ex_1_546
  · exact ex_1_547
  · exact ex_1_548
  · exact ex_1_549
  · exact ex_1_550
  · exact ex_1_551
  · exact ex_1_552
  · exact ex_1_553
  · exact ex_1_554
  · exact ex_1_555

private theorem rng_1 (b : ℕ) (hlo : 406 ≤ b) (hN : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 1 ^ 2 = 6 * 4 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 1 % 3 ∨ A ≤ 2 * 1) := by
  rcases Nat.lt_or_ge b 431 with h431 | h431
  · exact blk_1_406_430 b hlo (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge b 456 with h456 | h456
  · exact blk_1_431_455 b h431 (Nat.lt_succ_iff.mp h456)
  rcases Nat.lt_or_ge b 481 with h481 | h481
  · exact blk_1_456_480 b h456 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge b 506 with h506 | h506
  · exact blk_1_481_505 b h481 (Nat.lt_succ_iff.mp h506)
  rcases Nat.lt_or_ge b 531 with h531 | h531
  · exact blk_1_506_530 b h506 (Nat.lt_succ_iff.mp h531)
  exact blk_1_531_555 b h531 hN

private theorem ex_2_406 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 406 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 57, by decide, by decide, by decide⟩
private theorem ex_2_407 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 407 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 53, by decide, by decide, by decide⟩
private theorem ex_2_408 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 408 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 57, by decide, by decide, by decide⟩
private theorem ex_2_409 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 409 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 45, by decide, by decide, by decide⟩
private theorem ex_2_410 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 410 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 49, by decide, by decide, by decide⟩
private theorem ex_2_411 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 411 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 37, by decide, by decide, by decide⟩
private theorem ex_2_412 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 412 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 57, by decide, by decide, by decide⟩
private theorem ex_2_413 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 413 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 43, by decide, by decide, by decide⟩
private theorem ex_2_414 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 414 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 55, by decide, by decide, by decide⟩
private theorem ex_2_415 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 415 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 51, by decide, by decide, by decide⟩
private theorem ex_2_416 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 416 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 17, by decide, by decide, by decide⟩
private theorem ex_2_417 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 417 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 76, 21, by decide, by decide, by decide⟩
private theorem ex_2_418 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 418 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 57, by decide, by decide, by decide⟩
private theorem ex_2_419 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 419 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 38, 51, by decide, by decide, by decide⟩
private theorem ex_2_420 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 420 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 55, by decide, by decide, by decide⟩
private theorem ex_2_421 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 421 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 3, by decide, by decide, by decide⟩
private theorem ex_2_422 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 422 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 57, by decide, by decide, by decide⟩
private theorem ex_2_423 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 423 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 53, by decide, by decide, by decide⟩
private theorem ex_2_424 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 424 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 26, 55, by decide, by decide, by decide⟩
private theorem ex_2_425 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 425 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 35, by decide, by decide, by decide⟩
private theorem ex_2_426 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 426 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 57, by decide, by decide, by decide⟩
private theorem ex_2_427 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 427 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 55, by decide, by decide, by decide⟩
private theorem ex_2_428 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 428 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 15, by decide, by decide, by decide⟩
private theorem ex_2_429 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 429 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 72, 29, by decide, by decide, by decide⟩
private theorem ex_2_430 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 430 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 39, by decide, by decide, by decide⟩
private theorem ex_2_431 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 431 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 57, by decide, by decide, by decide⟩
private theorem ex_2_432 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 432 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 49, by decide, by decide, by decide⟩
private theorem ex_2_433 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 433 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 27, by decide, by decide, by decide⟩
private theorem ex_2_434 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 434 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 55, by decide, by decide, by decide⟩
private theorem ex_2_435 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 435 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 59, by decide, by decide, by decide⟩
private theorem ex_2_436 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 436 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 57, by decide, by decide, by decide⟩
private theorem ex_2_437 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 437 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 59, by decide, by decide, by decide⟩
private theorem ex_2_438 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 438 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 30, 55, by decide, by decide, by decide⟩
private theorem ex_2_439 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 439 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 59, by decide, by decide, by decide⟩
private theorem ex_2_440 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 440 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 8, 59, by decide, by decide, by decide⟩
private theorem ex_2_441 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 441 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 59, by decide, by decide, by decide⟩
private theorem ex_2_442 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 442 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 33, by decide, by decide, by decide⟩
private theorem ex_2_443 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 443 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 37, by decide, by decide, by decide⟩
private theorem ex_2_444 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 444 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 59, by decide, by decide, by decide⟩
private theorem ex_2_445 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 445 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 47, by decide, by decide, by decide⟩
private theorem ex_2_446 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 446 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 23, by decide, by decide, by decide⟩
private theorem ex_2_447 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 447 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 59, by decide, by decide, by decide⟩
private theorem ex_2_448 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 448 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 57, by decide, by decide, by decide⟩
private theorem ex_2_449 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 449 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 56, 45, by decide, by decide, by decide⟩
private theorem ex_2_450 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 450 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 55, by decide, by decide, by decide⟩
private theorem ex_2_451 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 451 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 59, by decide, by decide, by decide⟩
private theorem ex_2_452 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 452 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 76, 27, by decide, by decide, by decide⟩
private theorem ex_2_453 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 453 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 76, 27, by decide, by decide, by decide⟩
private theorem ex_2_454 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 454 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 34, 55, by decide, by decide, by decide⟩
private theorem ex_2_455 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 455 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 59, by decide, by decide, by decide⟩
private theorem ex_2_456 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 456 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 49, by decide, by decide, by decide⟩
private theorem ex_2_457 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 457 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 51, by decide, by decide, by decide⟩
private theorem ex_2_458 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 458 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 47, by decide, by decide, by decide⟩
private theorem ex_2_459 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 459 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 70, 35, by decide, by decide, by decide⟩
private theorem ex_2_460 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 460 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 20, 59, by decide, by decide, by decide⟩
private theorem ex_2_461 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 461 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 53, by decide, by decide, by decide⟩
private theorem ex_2_462 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 462 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 57, by decide, by decide, by decide⟩
private theorem ex_2_463 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 463 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 45, by decide, by decide, by decide⟩
private theorem ex_2_464 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 464 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 60, 43, by decide, by decide, by decide⟩
private theorem ex_2_465 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 465 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 61, by decide, by decide, by decide⟩
private theorem ex_2_466 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 466 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 61, by decide, by decide, by decide⟩
private theorem ex_2_467 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 467 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 61, by decide, by decide, by decide⟩
private theorem ex_2_468 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 468 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 55, by decide, by decide, by decide⟩
private theorem ex_2_469 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 469 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 8, 61, by decide, by decide, by decide⟩
private theorem ex_2_470 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 470 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 57, by decide, by decide, by decide⟩
private theorem ex_2_471 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 471 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 61, by decide, by decide, by decide⟩
private theorem ex_2_472 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 472 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 9, by decide, by decide, by decide⟩
private theorem ex_2_473 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 473 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 44, 53, by decide, by decide, by decide⟩
private theorem ex_2_474 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 474 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 61, by decide, by decide, by decide⟩
private theorem ex_2_475 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 475 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 21, by decide, by decide, by decide⟩
private theorem ex_2_476 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 476 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 86, 9, by decide, by decide, by decide⟩
private theorem ex_2_477 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 477 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 61, by decide, by decide, by decide⟩
private theorem ex_2_478 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 478 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 57, by decide, by decide, by decide⟩
private theorem ex_2_479 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 479 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 68, 39, by decide, by decide, by decide⟩
private theorem ex_2_480 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 480 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 68, 39, by decide, by decide, by decide⟩
private theorem ex_2_481 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 481 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 50, 51, by decide, by decide, by decide⟩
private theorem ex_2_482 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 482 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 49, by decide, by decide, by decide⟩
private theorem ex_2_483 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 483 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 53, by decide, by decide, by decide⟩
private theorem ex_2_484 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 484 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 59, by decide, by decide, by decide⟩
private theorem ex_2_485 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 485 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 61, by decide, by decide, by decide⟩
private theorem ex_2_486 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 486 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 47, by decide, by decide, by decide⟩
private theorem ex_2_487 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 487 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 57, by decide, by decide, by decide⟩
private theorem ex_2_488 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 488 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 55, by decide, by decide, by decide⟩
private theorem ex_2_489 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 489 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 18, 61, by decide, by decide, by decide⟩
private theorem ex_2_490 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 490 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 15, by decide, by decide, by decide⟩
private theorem ex_2_491 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 491 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 59, by decide, by decide, by decide⟩
private theorem ex_2_492 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 492 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 80, 27, by decide, by decide, by decide⟩
private theorem ex_2_493 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 493 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 62, 45, by decide, by decide, by decide⟩
private theorem ex_2_494 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 494 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 51, by decide, by decide, by decide⟩
private theorem ex_2_495 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 495 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 61, by decide, by decide, by decide⟩
private theorem ex_2_496 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 496 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 63, by decide, by decide, by decide⟩
private theorem ex_2_497 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 497 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 63, by decide, by decide, by decide⟩
private theorem ex_2_498 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 498 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 63, by decide, by decide, by decide⟩
private theorem ex_2_499 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 499 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 32, 59, by decide, by decide, by decide⟩
private theorem ex_2_500 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 500 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 31, by decide, by decide, by decide⟩
private theorem ex_2_501 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 501 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 24, 61, by decide, by decide, by decide⟩
private theorem ex_2_502 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 502 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 63, by decide, by decide, by decide⟩
private theorem ex_2_503 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 503 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 66, 43, by decide, by decide, by decide⟩
private theorem ex_2_504 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 504 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 78, 31, by decide, by decide, by decide⟩
private theorem ex_2_505 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 505 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 12, 63, by decide, by decide, by decide⟩
private theorem ex_2_506 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 506 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 1, by decide, by decide, by decide⟩
private theorem ex_2_507 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 507 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 61, by decide, by decide, by decide⟩
private theorem ex_2_508 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 508 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 63, by decide, by decide, by decide⟩
private theorem ex_2_509 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 509 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 5, by decide, by decide, by decide⟩
private theorem ex_2_510 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 510 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 46, 55, by decide, by decide, by decide⟩
private theorem ex_2_511 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 511 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 82, 27, by decide, by decide, by decide⟩
private theorem ex_2_512 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 512 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 7, by decide, by decide, by decide⟩
private theorem ex_2_513 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 513 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 37, by decide, by decide, by decide⟩
private theorem ex_2_514 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 514 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 28, 61, by decide, by decide, by decide⟩
private theorem ex_2_515 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 515 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 28, 61, by decide, by decide, by decide⟩
private theorem ex_2_516 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 516 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 63, by decide, by decide, by decide⟩
private theorem ex_2_517 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 517 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 21, by decide, by decide, by decide⟩
private theorem ex_2_518 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 518 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨32, 76, 33, by decide, by decide, by decide⟩
private theorem ex_2_519 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 519 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 84, 25, by decide, by decide, by decide⟩
private theorem ex_2_520 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 520 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 53, by decide, by decide, by decide⟩
private theorem ex_2_521 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 521 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 61, by decide, by decide, by decide⟩
private theorem ex_2_522 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 522 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 55, by decide, by decide, by decide⟩
private theorem ex_2_523 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 523 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 48, 55, by decide, by decide, by decide⟩
private theorem ex_2_524 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 524 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨20, 36, 59, by decide, by decide, by decide⟩
private theorem ex_2_525 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 525 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 59, by decide, by decide, by decide⟩
private theorem ex_2_526 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 526 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 22, 63, by decide, by decide, by decide⟩
private theorem ex_2_527 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 527 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 13, by decide, by decide, by decide⟩
private theorem ex_2_528 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 528 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 2, 65, by decide, by decide, by decide⟩
private theorem ex_2_529 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 529 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 4, 65, by decide, by decide, by decide⟩
private theorem ex_2_530 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 530 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 6, 65, by decide, by decide, by decide⟩
private theorem ex_2_531 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 531 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 92, 3, by decide, by decide, by decide⟩
private theorem ex_2_532 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 532 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 74, 39, by decide, by decide, by decide⟩
private theorem ex_2_533 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 533 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 54, 53, by decide, by decide, by decide⟩
private theorem ex_2_534 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 534 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 10, 65, by decide, by decide, by decide⟩
private theorem ex_2_535 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 535 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 58, 51, by decide, by decide, by decide⟩
private theorem ex_2_536 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 536 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 80, 33, by decide, by decide, by decide⟩
private theorem ex_2_537 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 537 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 34, 61, by decide, by decide, by decide⟩
private theorem ex_2_538 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 538 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 26, 63, by decide, by decide, by decide⟩
private theorem ex_2_539 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 539 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 88, 21, by decide, by decide, by decide⟩
private theorem ex_2_540 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 540 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 14, 65, by decide, by decide, by decide⟩
private theorem ex_2_541 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 541 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 34, 61, by decide, by decide, by decide⟩
private theorem ex_2_542 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 542 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 90, 17, by decide, by decide, by decide⟩
private theorem ex_2_543 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 543 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 68, 45, by decide, by decide, by decide⟩
private theorem ex_2_544 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 544 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 16, 65, by decide, by decide, by decide⟩
private theorem ex_2_545 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 545 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 42, 59, by decide, by decide, by decide⟩
private theorem ex_2_546 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 546 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 36, 61, by decide, by decide, by decide⟩
private theorem ex_2_547 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 547 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 52, 55, by decide, by decide, by decide⟩
private theorem ex_2_548 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 548 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 18, 65, by decide, by decide, by decide⟩
private theorem ex_2_549 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 549 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨14, 42, 59, by decide, by decide, by decide⟩
private theorem ex_2_550 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 550 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨4, 48, 57, by decide, by decide, by decide⟩
private theorem ex_2_551 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 551 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 78, 37, by decide, by decide, by decide⟩
private theorem ex_2_552 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 552 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 30, 63, by decide, by decide, by decide⟩
private theorem ex_2_553 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 553 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 86, 27, by decide, by decide, by decide⟩
private theorem ex_2_554 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 554 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨8, 20, 65, by decide, by decide, by decide⟩
private theorem ex_2_555 : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * 555 + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := ⟨2, 38, 61, by decide, by decide, by decide⟩

private theorem blk_2_406_430 (b : ℕ) (hlo : 406 ≤ b) (hhi : b ≤ 430) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_406
  · exact ex_2_407
  · exact ex_2_408
  · exact ex_2_409
  · exact ex_2_410
  · exact ex_2_411
  · exact ex_2_412
  · exact ex_2_413
  · exact ex_2_414
  · exact ex_2_415
  · exact ex_2_416
  · exact ex_2_417
  · exact ex_2_418
  · exact ex_2_419
  · exact ex_2_420
  · exact ex_2_421
  · exact ex_2_422
  · exact ex_2_423
  · exact ex_2_424
  · exact ex_2_425
  · exact ex_2_426
  · exact ex_2_427
  · exact ex_2_428
  · exact ex_2_429
  · exact ex_2_430
private theorem blk_2_431_455 (b : ℕ) (hlo : 431 ≤ b) (hhi : b ≤ 455) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_431
  · exact ex_2_432
  · exact ex_2_433
  · exact ex_2_434
  · exact ex_2_435
  · exact ex_2_436
  · exact ex_2_437
  · exact ex_2_438
  · exact ex_2_439
  · exact ex_2_440
  · exact ex_2_441
  · exact ex_2_442
  · exact ex_2_443
  · exact ex_2_444
  · exact ex_2_445
  · exact ex_2_446
  · exact ex_2_447
  · exact ex_2_448
  · exact ex_2_449
  · exact ex_2_450
  · exact ex_2_451
  · exact ex_2_452
  · exact ex_2_453
  · exact ex_2_454
  · exact ex_2_455
private theorem blk_2_456_480 (b : ℕ) (hlo : 456 ≤ b) (hhi : b ≤ 480) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_456
  · exact ex_2_457
  · exact ex_2_458
  · exact ex_2_459
  · exact ex_2_460
  · exact ex_2_461
  · exact ex_2_462
  · exact ex_2_463
  · exact ex_2_464
  · exact ex_2_465
  · exact ex_2_466
  · exact ex_2_467
  · exact ex_2_468
  · exact ex_2_469
  · exact ex_2_470
  · exact ex_2_471
  · exact ex_2_472
  · exact ex_2_473
  · exact ex_2_474
  · exact ex_2_475
  · exact ex_2_476
  · exact ex_2_477
  · exact ex_2_478
  · exact ex_2_479
  · exact ex_2_480
private theorem blk_2_481_505 (b : ℕ) (hlo : 481 ≤ b) (hhi : b ≤ 505) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_481
  · exact ex_2_482
  · exact ex_2_483
  · exact ex_2_484
  · exact ex_2_485
  · exact ex_2_486
  · exact ex_2_487
  · exact ex_2_488
  · exact ex_2_489
  · exact ex_2_490
  · exact ex_2_491
  · exact ex_2_492
  · exact ex_2_493
  · exact ex_2_494
  · exact ex_2_495
  · exact ex_2_496
  · exact ex_2_497
  · exact ex_2_498
  · exact ex_2_499
  · exact ex_2_500
  · exact ex_2_501
  · exact ex_2_502
  · exact ex_2_503
  · exact ex_2_504
  · exact ex_2_505
private theorem blk_2_506_530 (b : ℕ) (hlo : 506 ≤ b) (hhi : b ≤ 530) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_506
  · exact ex_2_507
  · exact ex_2_508
  · exact ex_2_509
  · exact ex_2_510
  · exact ex_2_511
  · exact ex_2_512
  · exact ex_2_513
  · exact ex_2_514
  · exact ex_2_515
  · exact ex_2_516
  · exact ex_2_517
  · exact ex_2_518
  · exact ex_2_519
  · exact ex_2_520
  · exact ex_2_521
  · exact ex_2_522
  · exact ex_2_523
  · exact ex_2_524
  · exact ex_2_525
  · exact ex_2_526
  · exact ex_2_527
  · exact ex_2_528
  · exact ex_2_529
  · exact ex_2_530
private theorem blk_2_531_555 (b : ℕ) (hlo : 531 ≤ b) (hhi : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  interval_cases b
  · exact ex_2_531
  · exact ex_2_532
  · exact ex_2_533
  · exact ex_2_534
  · exact ex_2_535
  · exact ex_2_536
  · exact ex_2_537
  · exact ex_2_538
  · exact ex_2_539
  · exact ex_2_540
  · exact ex_2_541
  · exact ex_2_542
  · exact ex_2_543
  · exact ex_2_544
  · exact ex_2_545
  · exact ex_2_546
  · exact ex_2_547
  · exact ex_2_548
  · exact ex_2_549
  · exact ex_2_550
  · exact ex_2_551
  · exact ex_2_552
  · exact ex_2_553
  · exact ex_2_554
  · exact ex_2_555

private theorem rng_2 (b : ℕ) (hlo : 406 ≤ b) (hN : b ≤ 555) : ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * 2 ^ 2 = 6 * (8 * b + 5) ∧ A ≤ B ∧ (A % 3 = 2 % 3 ∨ A ≤ 2 * 2) := by
  rcases Nat.lt_or_ge b 431 with h431 | h431
  · exact blk_2_406_430 b hlo (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge b 456 with h456 | h456
  · exact blk_2_431_455 b h431 (Nat.lt_succ_iff.mp h456)
  rcases Nat.lt_or_ge b 481 with h481 | h481
  · exact blk_2_456_480 b h456 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge b 506 with h506 | h506
  · exact blk_2_481_505 b h481 (Nat.lt_succ_iff.mp h506)
  rcases Nat.lt_or_ge b 531 with h531 | h531
  · exact blk_2_506_530 b h506 (Nat.lt_succ_iff.mp h531)
  exact blk_2_531_555 b h531 hN

def H1 : Prop :=
  ∀ b : ℕ, 405 < b → b ≤ 555 → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

def H2 : Prop :=
  ∀ b : ℕ, 555 < b → ∀ a : ℕ, a < 3 →
    let n := if a = 1 then 4 * (8 * b + 5) else 8 * b + 5
    let s : ℕ := if a = 2 then 2 else 1
    ∃ A B W : ℕ, A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 + 2 * s ^ 2 = 6 * n ∧ A ≤ B ∧ (A % 3 = s % 3 ∨ A ≤ 2 * s)

theorem H1_holds : H1 := by
  intro b hlo hN a ha
  have hl : 406 ≤ b := by omega
  interval_cases a
  · refine Eq.mpr ?_ (rng_0 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_1 b hl hN); dsimp only; norm_num; try ring_nf
  · refine Eq.mpr ?_ (rng_2 b hl hN); dsimp only; norm_num; try ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a273432_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 b hb a ha
  by_cases hle : b ≤ 555
  · exact h1 b hb hle a ha
  · exact h2 b (by omega) a ha

end OMA.R_oeis_a273432_R1_H4_R1_H1_R1_H2_R1
