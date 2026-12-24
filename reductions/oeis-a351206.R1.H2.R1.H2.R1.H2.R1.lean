import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 421 ≤ n ≤ 570 satisfies oeis-a351206.
  The leftover is every n > 570.
-/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1

private theorem exists_421 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 421 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 422 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 423 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 424 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 425 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 426 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 427 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 3, 20, 23, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 428 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 0, 17, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 429 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 8, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 430 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 3, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 431 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 432 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 433 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 434 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 13, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 435 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 3, 8, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 436 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 2, 11, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 437 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 438 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 439 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 6, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 440 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 441 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 442 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 5, 14, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 443 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 14, 15, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 444 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 8, 17, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 445 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 8, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 446 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 447 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 448 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 0, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 449 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 1, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 450 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 1, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 451 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 1, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 452 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 7, 12, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 453 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 8, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 454 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 455 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 456 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 457 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 4, 5, 65, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 458 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 17, 21, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 459 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 8, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 460 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 8, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 461 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 8, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 462 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 5, 18, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 463 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 464 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 465 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 466 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 467 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 11, 16, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 468 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 11, 16, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 469 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 470 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 471 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 472 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 5, 16, 85, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 473 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 5, 7, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 474 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 5, 7, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 475 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 7, 8, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 476 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 2, 11, 293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 477 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 14, 17, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 478 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 2, 11, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 479 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 9, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 480 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 481 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 482 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 3, 10, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 483 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 11, 16, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 484 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 485 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 486 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 487 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 1, 6, 39, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 488 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 489 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 5, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 490 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 3, 9, 11, 183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 491 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 7, 8, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 492 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 1, 9, 26, 797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 493 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 10, 13, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 494 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 1, 10, 13, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 495 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 3, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 496 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 2, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 497 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 4, 9, 17, 93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 498 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 7, 8, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 499 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 5, 28, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 500 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 501 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 4, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 502 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 503 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 9, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 504 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 505 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 506 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 507 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 0, 1, 38, 653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 508 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 4, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 509 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 4, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 510 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 4, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 511 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 9, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 512 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 513 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 514 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 5, 13, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 515 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 3, 9, 212, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 516 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 4, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 517 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 1, 25, 34, 235, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 518 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 7, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 519 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 520 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 521 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 3, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 522 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 3, 19, 167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 523 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 1, 8, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 524 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 4, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 525 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 4, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 526 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 8, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 527 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 8, 14, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 528 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 4, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 529 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 530 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 531 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 532 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 3, 19, 20, 205, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 533 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 7, 12, 115, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 534 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 7, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 535 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 536 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 537 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 538 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 539 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 1, 6, 47, 267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 540 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 541 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 542 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 543 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 544 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 9, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 545 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 546 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 547 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 3, 9, 30, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 548 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 3, 11, 16, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 549 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 3, 6, 141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 550 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 551 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 552 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 553 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 554 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 3, 5, 7, 71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 555 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 8, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 556 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 557 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 558 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 4, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 559 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 6, 9, 139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 560 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 9, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 561 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 3, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 562 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 8, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 563 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 3, 11, 13, 192, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 564 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 8, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 565 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 566 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 9, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 567 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 0, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 568 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 1, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 569 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 1, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 570 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 1, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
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
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
private theorem exists_block_561_570 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 570) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  interval_cases n
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570

private theorem exists_of_range (n : ℕ) (hn : 420 < n) (hN : n ≤ 570) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h441)
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461)
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561)
  exact exists_block_561_570 n h561 hN

def H1 : Prop :=
  ∀ n : ℕ, 420 < n → n ≤ 570 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 570 < n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 570 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1
