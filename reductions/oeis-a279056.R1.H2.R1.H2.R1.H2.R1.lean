import OMAReductions.R_oeis_a279056_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a279056.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a279056_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ w x y z : ℕ, 0 < w ∧ 471 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 9, 13, 14, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_472 : ∃ w x y z : ℕ, 0 < w ∧ 472 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 0, 18, 12, by norm_num, by norm_num, ⟨72, by norm_num⟩⟩
private theorem exists_473 : ∃ w x y z : ℕ, 0 < w ∧ 473 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 4, 0, 21, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_474 : ∃ w x y z : ℕ, 0 < w ∧ 474 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 21, 4, by norm_num, by norm_num, ⟨76, by norm_num⟩⟩
private theorem exists_475 : ∃ w x y z : ℕ, 0 < w ∧ 475 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 17, 13, by norm_num, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_476 : ∃ w x y z : ℕ, 0 < w ∧ 476 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 1, 15, 15, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_477 : ∃ w x y z : ℕ, 0 < w ∧ 477 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 21, 4, by norm_num, by norm_num, ⟨76, by norm_num⟩⟩
private theorem exists_478 : ∃ w x y z : ℕ, 0 < w ∧ 478 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 17, 13, by norm_num, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_479 : ∃ w x y z : ℕ, 0 < w ∧ 479 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 6, 19, 9, by norm_num, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_480 : ∃ w x y z : ℕ, 0 < w ∧ 480 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨8, 4, 0, 20, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_481 : ∃ w x y z : ℕ, 0 < w ∧ 481 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 20, 8, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_482 : ∃ w x y z : ℕ, 0 < w ∧ 482 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 0, 20, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_483 : ∃ w x y z : ℕ, 0 < w ∧ 483 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 16, 15, by norm_num, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_484 : ∃ w x y z : ℕ, 0 < w ∧ 484 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 20, 8, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_485 : ∃ w x y z : ℕ, 0 < w ∧ 485 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 0, 22, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_486 : ∃ w x y z : ℕ, 0 < w ∧ 486 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 0, 22, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_487 : ∃ w x y z : ℕ, 0 < w ∧ 487 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 22, 1, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_488 : ∃ w x y z : ℕ, 0 < w ∧ 488 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 0, 0, 22, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_489 : ∃ w x y z : ℕ, 0 < w ∧ 489 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 0, 22, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_490 : ∃ w x y z : ℕ, 0 < w ∧ 490 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 22, 1, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_491 : ∃ w x y z : ℕ, 0 < w ∧ 491 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 3, 15, by norm_num, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_492 : ∃ w x y z : ℕ, 0 < w ∧ 492 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 16, 10, 10, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_493 : ∃ w x y z : ℕ, 0 < w ∧ 493 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 0, 0, 22, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_494 : ∃ w x y z : ℕ, 0 < w ∧ 494 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 3, 15, by norm_num, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_495 : ∃ w x y z : ℕ, 0 < w ∧ 495 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 1, 22, 1, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_496 : ∃ w x y z : ℕ, 0 < w ∧ 496 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 4, 20, 8, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_497 : ∃ w x y z : ℕ, 0 < w ∧ 497 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 9, 0, 20, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_498 : ∃ w x y z : ℕ, 0 < w ∧ 498 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 16, 15, by norm_num, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_499 : ∃ w x y z : ℕ, 0 < w ∧ 499 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 11, 11, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_500 : ∃ w x y z : ℕ, 0 < w ∧ 500 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 0, 0, 22, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_501 : ∃ w x y z : ℕ, 0 < w ∧ 501 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 0, 22, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_502 : ∃ w x y z : ℕ, 0 < w ∧ 502 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 11, 11, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_503 : ∃ w x y z : ℕ, 0 < w ∧ 503 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 6, 19, 9, by norm_num, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_504 : ∃ w x y z : ℕ, 0 < w ∧ 504 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 0, 22, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_505 : ∃ w x y z : ℕ, 0 < w ∧ 505 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 4, 20, 8, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_506 : ∃ w x y z : ℕ, 0 < w ∧ 506 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 4, 16, 15, by norm_num, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_507 : ∃ w x y z : ℕ, 0 < w ∧ 507 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 16, 11, 11, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_508 : ∃ w x y z : ℕ, 0 < w ∧ 508 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨10, 4, 14, 14, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_509 : ∃ w x y z : ℕ, 0 < w ∧ 509 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 4, 0, 22, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_510 : ∃ w x y z : ℕ, 0 < w ∧ 510 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 1, 0, 22, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_511 : ∃ w x y z : ℕ, 0 < w ∧ 511 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 1, 22, 1, by norm_num, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_512 : ∃ w x y z : ℕ, 0 < w ∧ 512 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨16, 0, 0, 16, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_513 : ∃ w x y z : ℕ, 0 < w ∧ 513 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 16, 16, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_514 : ∃ w x y z : ℕ, 0 < w ∧ 514 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 16, 16, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_515 : ∃ w x y z : ℕ, 0 < w ∧ 515 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 16, 3, 15, by norm_num, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_516 : ∃ w x y z : ℕ, 0 < w ∧ 516 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 0, 16, 16, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_517 : ∃ w x y z : ℕ, 0 < w ∧ 517 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 22, 4, by norm_num, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_518 : ∃ w x y z : ℕ, 0 < w ∧ 518 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 1, 16, 15, by norm_num, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_519 : ∃ w x y z : ℕ, 0 < w ∧ 519 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨10, 9, 13, 13, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_520 : ∃ w x y z : ℕ, 0 < w ∧ 520 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 22, 4, by norm_num, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_521 : ∃ w x y z : ℕ, 0 < w ∧ 521 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 0, 16, 16, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_522 : ∃ w x y z : ℕ, 0 < w ∧ 522 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 3, 16, by norm_num, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_523 : ∃ w x y z : ℕ, 0 < w ∧ 523 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 20, 11, by norm_num, by norm_num, ⟨89, by norm_num⟩⟩
private theorem exists_524 : ∃ w x y z : ℕ, 0 < w ∧ 524 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 19, 9, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_525 : ∃ w x y z : ℕ, 0 < w ∧ 525 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 3, 16, by norm_num, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_526 : ∃ w x y z : ℕ, 0 < w ∧ 526 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 20, 11, by norm_num, by norm_num, ⟨89, by norm_num⟩⟩
private theorem exists_527 : ∃ w x y z : ℕ, 0 < w ∧ 527 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 9, 19, 9, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_528 : ∃ w x y z : ℕ, 0 < w ∧ 528 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 0, 16, 16, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_529 : ∃ w x y z : ℕ, 0 < w ∧ 529 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 16, 16, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_530 : ∃ w x y z : ℕ, 0 < w ∧ 530 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 0, 23, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_531 : ∃ w x y z : ℕ, 0 < w ∧ 531 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 0, 23, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_532 : ∃ w x y z : ℕ, 0 < w ∧ 532 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 19, 13, by norm_num, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_533 : ∃ w x y z : ℕ, 0 < w ∧ 533 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 0, 0, 23, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_534 : ∃ w x y z : ℕ, 0 < w ∧ 534 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 0, 23, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_535 : ∃ w x y z : ℕ, 0 < w ∧ 535 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 22, 7, 1, by norm_num, by norm_num, ⟨104, by norm_num⟩⟩
private theorem exists_536 : ∃ w x y z : ℕ, 0 < w ∧ 536 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 4, 0, 22, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_537 : ∃ w x y z : ℕ, 0 < w ∧ 537 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 18, 14, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_538 : ∃ w x y z : ℕ, 0 < w ∧ 538 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 5, 16, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_539 : ∃ w x y z : ℕ, 0 < w ∧ 539 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 1, 0, 23, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_540 : ∃ w x y z : ℕ, 0 < w ∧ 540 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 18, 14, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_541 : ∃ w x y z : ℕ, 0 < w ∧ 541 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 5, 16, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_542 : ∃ w x y z : ℕ, 0 < w ∧ 542 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨8, 6, 19, 9, by norm_num, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_543 : ∃ w x y z : ℕ, 0 < w ∧ 543 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 19, 10, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_544 : ∃ w x y z : ℕ, 0 < w ∧ 544 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 4, 16, 16, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_545 : ∃ w x y z : ℕ, 0 < w ∧ 545 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 12, 12, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_546 : ∃ w x y z : ℕ, 0 < w ∧ 546 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 0, 23, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_547 : ∃ w x y z : ℕ, 0 < w ∧ 547 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 17, 16, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_548 : ∃ w x y z : ℕ, 0 < w ∧ 548 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 12, 12, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_549 : ∃ w x y z : ℕ, 0 < w ∧ 549 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 6, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_550 : ∃ w x y z : ℕ, 0 < w ∧ 550 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 17, 16, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_551 : ∃ w x y z : ℕ, 0 < w ∧ 551 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 9, 19, 10, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_552 : ∃ w x y z : ℕ, 0 < w ∧ 552 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 6, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_553 : ∃ w x y z : ℕ, 0 < w ∧ 553 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 16, 12, 12, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_554 : ∃ w x y z : ℕ, 0 < w ∧ 554 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 4, 0, 23, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_555 : ∃ w x y z : ℕ, 0 < w ∧ 555 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 1, 17, 16, by norm_num, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_556 : ∃ w x y z : ℕ, 0 < w ∧ 556 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 23, 5, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_557 : ∃ w x y z : ℕ, 0 < w ∧ 557 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 16, 6, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_558 : ∃ w x y z : ℕ, 0 < w ∧ 558 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 9, 19, 10, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_559 : ∃ w x y z : ℕ, 0 < w ∧ 559 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 23, 5, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_560 : ∃ w x y z : ℕ, 0 < w ∧ 560 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 16, 12, 12, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_561 : ∃ w x y z : ℕ, 0 < w ∧ 561 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 20, 12, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_562 : ∃ w x y z : ℕ, 0 < w ∧ 562 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 23, 4, by norm_num, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_563 : ∃ w x y z : ℕ, 0 < w ∧ 563 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 20, 9, by norm_num, by norm_num, ⟨93, by norm_num⟩⟩
private theorem exists_564 : ∃ w x y z : ℕ, 0 < w ∧ 564 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 20, 12, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_565 : ∃ w x y z : ℕ, 0 < w ∧ 565 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 23, 4, by norm_num, by norm_num, ⟨84, by norm_num⟩⟩
private theorem exists_566 : ∃ w x y z : ℕ, 0 < w ∧ 566 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 0, 22, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_567 : ∃ w x y z : ℕ, 0 < w ∧ 567 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 9, 19, 10, by norm_num, by norm_num, ⟨87, by norm_num⟩⟩
private theorem exists_568 : ∃ w x y z : ℕ, 0 < w ∧ 568 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨10, 0, 18, 12, by norm_num, by norm_num, ⟨72, by norm_num⟩⟩
private theorem exists_569 : ∃ w x y z : ℕ, 0 < w ∧ 569 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 9, 0, 22, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_570 : ∃ w x y z : ℕ, 0 < w ∧ 570 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 22, 7, 6, by norm_num, by norm_num, ⟨104, by norm_num⟩⟩
private theorem exists_571 : ∃ w x y z : ℕ, 0 < w ∧ 571 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 5, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_572 : ∃ w x y z : ℕ, 0 < w ∧ 572 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 4, 18, 14, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_573 : ∃ w x y z : ℕ, 0 < w ∧ 573 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 22, 7, 6, by norm_num, by norm_num, ⟨104, by norm_num⟩⟩
private theorem exists_574 : ∃ w x y z : ℕ, 0 < w ∧ 574 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 5, 17, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_575 : ∃ w x y z : ℕ, 0 < w ∧ 575 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 22, 3, 9, by norm_num, by norm_num, ⟨100, by norm_num⟩⟩
private theorem exists_576 : ∃ w x y z : ℕ, 0 < w ∧ 576 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 4, 20, 12, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_577 : ∃ w x y z : ℕ, 0 < w ∧ 577 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 0, 24, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_578 : ∃ w x y z : ℕ, 0 < w ∧ 578 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 0, 24, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_579 : ∃ w x y z : ℕ, 0 < w ∧ 579 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 17, 17, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_580 : ∃ w x y z : ℕ, 0 < w ∧ 580 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 17, 17, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_581 : ∃ w x y z : ℕ, 0 < w ∧ 581 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 0, 18, 16, by norm_num, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_582 : ∃ w x y z : ℕ, 0 < w ∧ 582 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 24, 2, by norm_num, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_583 : ∃ w x y z : ℕ, 0 < w ∧ 583 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 1, 17, 17, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_584 : ∃ w x y z : ℕ, 0 < w ∧ 584 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 0, 18, 16, by norm_num, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_585 : ∃ w x y z : ℕ, 0 < w ∧ 585 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 18, 2, by norm_num, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_586 : ∃ w x y z : ℕ, 0 < w ∧ 586 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 1, 0, 24, by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_587 : ∃ w x y z : ℕ, 0 < w ∧ 587 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 0, 17, 17, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_588 : ∃ w x y z : ℕ, 0 < w ∧ 588 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 18, 2, by norm_num, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_589 : ∃ w x y z : ℕ, 0 < w ∧ 589 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 0, 18, 16, by norm_num, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_590 : ∃ w x y z : ℕ, 0 < w ∧ 590 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 1, 24, 2, by norm_num, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_591 : ∃ w x y z : ℕ, 0 < w ∧ 591 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 1, 23, 5, by norm_num, by norm_num, ⟨91, by norm_num⟩⟩
private theorem exists_592 : ∃ w x y z : ℕ, 0 < w ∧ 592 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 0, 0, 24, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_593 : ∃ w x y z : ℕ, 0 < w ∧ 593 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 0, 24, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_594 : ∃ w x y z : ℕ, 0 < w ∧ 594 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 16, 16, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_595 : ∃ w x y z : ℕ, 0 < w ∧ 595 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 17, 17, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_596 : ∃ w x y z : ℕ, 0 < w ∧ 596 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 0, 24, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_597 : ∃ w x y z : ℕ, 0 < w ∧ 597 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 4, 18, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_598 : ∃ w x y z : ℕ, 0 < w ∧ 598 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 17, 17, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_599 : ∃ w x y z : ℕ, 0 < w ∧ 599 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨5, 22, 3, 9, by norm_num, by norm_num, ⟨100, by norm_num⟩⟩
private theorem exists_600 : ∃ w x y z : ℕ, 0 < w ∧ 600 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 4, 18, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_601 : ∃ w x y z : ℕ, 0 < w ∧ 601 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 4, 0, 24, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_602 : ∃ w x y z : ℕ, 0 < w ∧ 602 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 18, 14, by norm_num, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_603 : ∃ w x y z : ℕ, 0 < w ∧ 603 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 19, 15, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_604 : ∃ w x y z : ℕ, 0 < w ∧ 604 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 21, 9, by norm_num, by norm_num, ⟨99, by norm_num⟩⟩
private theorem exists_605 : ∃ w x y z : ℕ, 0 < w ∧ 605 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 9, 18, 14, by norm_num, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_606 : ∃ w x y z : ℕ, 0 < w ∧ 606 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 19, 15, by norm_num, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_607 : ∃ w x y z : ℕ, 0 < w ∧ 607 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 9, 21, 9, by norm_num, by norm_num, ⟨99, by norm_num⟩⟩
private theorem exists_608 : ∃ w x y z : ℕ, 0 < w ∧ 608 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨4, 4, 0, 24, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_609 : ∃ w x y z : ℕ, 0 < w ∧ 609 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 4, 24, 4, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_610 : ∃ w x y z : ℕ, 0 < w ∧ 610 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 8, 17, 16, by norm_num, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_611 : ∃ w x y z : ℕ, 0 < w ∧ 611 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 9, 0, 23, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_612 : ∃ w x y z : ℕ, 0 < w ∧ 612 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 4, 24, 4, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_613 : ∃ w x y z : ℕ, 0 < w ∧ 613 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 10, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_614 : ∃ w x y z : ℕ, 0 < w ∧ 614 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 9, 0, 23, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_615 : ∃ w x y z : ℕ, 0 < w ∧ 615 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 1, 18, 17, by norm_num, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_616 : ∃ w x y z : ℕ, 0 < w ∧ 616 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨2, 16, 10, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_617 : ∃ w x y z : ℕ, 0 < w ∧ 617 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 4, 24, 4, by norm_num, by norm_num, ⟨88, by norm_num⟩⟩
private theorem exists_618 : ∃ w x y z : ℕ, 0 < w ∧ 618 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨1, 16, 0, 19, by norm_num, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_619 : ∃ w x y z : ℕ, 0 < w ∧ 619 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨3, 9, 0, 23, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_620 : ∃ w x y z : ℕ, 0 < w ∧ 620 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare ((x : ℤ) ^ 3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))) :=
  ⟨6, 16, 18, 2, by norm_num, by norm_num, ⟨80, by norm_num⟩⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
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
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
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
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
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
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
private theorem exists_block_591_610 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 610) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
private theorem exists_block_611_620 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 620) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  interval_cases n
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620

private theorem exists_of_range (n : ℕ) (hn : 470 < n) (hN : n ≤ 620) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511)
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591)
  rcases Nat.lt_or_ge n 611 with h611 | h611
  · exact exists_block_591_610 n h591 (Nat.lt_succ_iff.mp h611)
  exact exists_block_611_620 n h611 hN

def H1 : Prop :=
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 0 < n → ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a279056_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0n
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h0n
  · exact h1 n hn h

end OMA.R_oeis_a279056_R1_H2_R1_H2_R1_H2_R1
