import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a262956.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ x w y : ℕ, 0 < y ∧ (471 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 471 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_472 : ∃ x w y : ℕ, 0 < y ∧ (472 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 472 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_473 : ∃ x w y : ℕ, 0 < y ∧ (473 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 473 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 14, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_474 : ∃ x w y : ℕ, 0 < y ∧ (474 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 474 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_475 : ∃ x w y : ℕ, 0 < y ∧ (475 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 475 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_476 : ∃ x w y : ℕ, 0 < y ∧ (476 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 476 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 18, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_477 : ∃ x w y : ℕ, 0 < y ∧ (477 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 477 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_478 : ∃ x w y : ℕ, 0 < y ∧ (478 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 478 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_479 : ∃ x w y : ℕ, 0 < y ∧ (479 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 479 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_480 : ∃ x w y : ℕ, 0 < y ∧ (480 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 480 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_481 : ∃ x w y : ℕ, 0 < y ∧ (481 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 481 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_482 : ∃ x w y : ℕ, 0 < y ∧ (482 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 482 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_483 : ∃ x w y : ℕ, 0 < y ∧ (483 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 483 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 18, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_484 : ∃ x w y : ℕ, 0 < y ∧ (484 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 484 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_485 : ∃ x w y : ℕ, 0 < y ∧ (485 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 485 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_486 : ∃ x w y : ℕ, 0 < y ∧ (486 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 486 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_487 : ∃ x w y : ℕ, 0 < y ∧ (487 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 487 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_488 : ∃ x w y : ℕ, 0 < y ∧ (488 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 488 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_489 : ∃ x w y : ℕ, 0 < y ∧ (489 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 489 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 3, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_490 : ∃ x w y : ℕ, 0 < y ∧ (490 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 490 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_491 : ∃ x w y : ℕ, 0 < y ∧ (491 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 491 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_492 : ∃ x w y : ℕ, 0 < y ∧ (492 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 492 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 20, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_493 : ∃ x w y : ℕ, 0 < y ∧ (493 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 493 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 21, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_494 : ∃ x w y : ℕ, 0 < y ∧ (494 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 494 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_495 : ∃ x w y : ℕ, 0 < y ∧ (495 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 495 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_496 : ∃ x w y : ℕ, 0 < y ∧ (496 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 496 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_497 : ∃ x w y : ℕ, 0 < y ∧ (497 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 497 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_498 : ∃ x w y : ℕ, 0 < y ∧ (498 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 498 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_499 : ∃ x w y : ℕ, 0 < y ∧ (499 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 499 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_500 : ∃ x w y : ℕ, 0 < y ∧ (500 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 500 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_501 : ∃ x w y : ℕ, 0 < y ∧ (501 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 501 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_502 : ∃ x w y : ℕ, 0 < y ∧ (502 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 502 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_503 : ∃ x w y : ℕ, 0 < y ∧ (503 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 503 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 22, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_504 : ∃ x w y : ℕ, 0 < y ∧ (504 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 504 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 6, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_505 : ∃ x w y : ℕ, 0 < y ∧ (505 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 505 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_506 : ∃ x w y : ℕ, 0 < y ∧ (506 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 506 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_507 : ∃ x w y : ℕ, 0 < y ∧ (507 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 507 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_508 : ∃ x w y : ℕ, 0 < y ∧ (508 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 508 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_509 : ∃ x w y : ℕ, 0 < y ∧ (509 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 509 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_510 : ∃ x w y : ℕ, 0 < y ∧ (510 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 510 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 16, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_511 : ∃ x w y : ℕ, 0 < y ∧ (511 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 511 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 18, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_512 : ∃ x w y : ℕ, 0 < y ∧ (512 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 512 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_513 : ∃ x w y : ℕ, 0 < y ∧ (513 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 513 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_514 : ∃ x w y : ℕ, 0 < y ∧ (514 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 514 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_515 : ∃ x w y : ℕ, 0 < y ∧ (515 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 515 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_516 : ∃ x w y : ℕ, 0 < y ∧ (516 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 516 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_517 : ∃ x w y : ℕ, 0 < y ∧ (517 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 517 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_518 : ∃ x w y : ℕ, 0 < y ∧ (518 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 518 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 16, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_519 : ∃ x w y : ℕ, 0 < y ∧ (519 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 519 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_520 : ∃ x w y : ℕ, 0 < y ∧ (520 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 520 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_521 : ∃ x w y : ℕ, 0 < y ∧ (521 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 521 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_522 : ∃ x w y : ℕ, 0 < y ∧ (522 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 522 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_523 : ∃ x w y : ℕ, 0 < y ∧ (523 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 523 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_524 : ∃ x w y : ℕ, 0 < y ∧ (524 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 524 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 24, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_525 : ∃ x w y : ℕ, 0 < y ∧ (525 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 525 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_526 : ∃ x w y : ℕ, 0 < y ∧ (526 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 526 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_527 : ∃ x w y : ℕ, 0 < y ∧ (527 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 527 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_528 : ∃ x w y : ℕ, 0 < y ∧ (528 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 528 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_529 : ∃ x w y : ℕ, 0 < y ∧ (529 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 529 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_530 : ∃ x w y : ℕ, 0 < y ∧ (530 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 530 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_531 : ∃ x w y : ℕ, 0 < y ∧ (531 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 531 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_532 : ∃ x w y : ℕ, 0 < y ∧ (532 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 532 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_533 : ∃ x w y : ℕ, 0 < y ∧ (533 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 533 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_534 : ∃ x w y : ℕ, 0 < y ∧ (534 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 534 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_535 : ∃ x w y : ℕ, 0 < y ∧ (535 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 535 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_536 : ∃ x w y : ℕ, 0 < y ∧ (536 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 536 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_537 : ∃ x w y : ℕ, 0 < y ∧ (537 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 537 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_538 : ∃ x w y : ℕ, 0 < y ∧ (538 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 538 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_539 : ∃ x w y : ℕ, 0 < y ∧ (539 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 539 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_540 : ∃ x w y : ℕ, 0 < y ∧ (540 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 540 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_541 : ∃ x w y : ℕ, 0 < y ∧ (541 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 541 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 15, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_542 : ∃ x w y : ℕ, 0 < y ∧ (542 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 542 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_543 : ∃ x w y : ℕ, 0 < y ∧ (543 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 543 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_544 : ∃ x w y : ℕ, 0 < y ∧ (544 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 544 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_545 : ∃ x w y : ℕ, 0 < y ∧ (545 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 545 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_546 : ∃ x w y : ℕ, 0 < y ∧ (546 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 546 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_547 : ∃ x w y : ℕ, 0 < y ∧ (547 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 547 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_548 : ∃ x w y : ℕ, 0 < y ∧ (548 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 548 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 14, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_549 : ∃ x w y : ℕ, 0 < y ∧ (549 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 549 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 6, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_550 : ∃ x w y : ℕ, 0 < y ∧ (550 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 550 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_551 : ∃ x w y : ℕ, 0 < y ∧ (551 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 551 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_552 : ∃ x w y : ℕ, 0 < y ∧ (552 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 552 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_553 : ∃ x w y : ℕ, 0 < y ∧ (553 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 553 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_554 : ∃ x w y : ℕ, 0 < y ∧ (554 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 554 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 20, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_555 : ∃ x w y : ℕ, 0 < y ∧ (555 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 555 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_556 : ∃ x w y : ℕ, 0 < y ∧ (556 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 556 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_557 : ∃ x w y : ℕ, 0 < y ∧ (557 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 557 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_558 : ∃ x w y : ℕ, 0 < y ∧ (558 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 558 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_559 : ∃ x w y : ℕ, 0 < y ∧ (559 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 559 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 20, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_560 : ∃ x w y : ℕ, 0 < y ∧ (560 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 560 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_561 : ∃ x w y : ℕ, 0 < y ∧ (561 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 561 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_562 : ∃ x w y : ℕ, 0 < y ∧ (562 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 562 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_563 : ∃ x w y : ℕ, 0 < y ∧ (563 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 563 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_564 : ∃ x w y : ℕ, 0 < y ∧ (564 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 564 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_565 : ∃ x w y : ℕ, 0 < y ∧ (565 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 565 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_566 : ∃ x w y : ℕ, 0 < y ∧ (566 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 566 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_567 : ∃ x w y : ℕ, 0 < y ∧ (567 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 567 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 19, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_568 : ∃ x w y : ℕ, 0 < y ∧ (568 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 568 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 22, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_569 : ∃ x w y : ℕ, 0 < y ∧ (569 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 569 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 20, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_570 : ∃ x w y : ℕ, 0 < y ∧ (570 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 570 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_571 : ∃ x w y : ℕ, 0 < y ∧ (571 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 571 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_572 : ∃ x w y : ℕ, 0 < y ∧ (572 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 572 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 20, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_573 : ∃ x w y : ℕ, 0 < y ∧ (573 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 573 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_574 : ∃ x w y : ℕ, 0 < y ∧ (574 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 574 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_575 : ∃ x w y : ℕ, 0 < y ∧ (575 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 575 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_576 : ∃ x w y : ℕ, 0 < y ∧ (576 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 576 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_577 : ∃ x w y : ℕ, 0 < y ∧ (577 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 577 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_578 : ∃ x w y : ℕ, 0 < y ∧ (578 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 578 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_579 : ∃ x w y : ℕ, 0 < y ∧ (579 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 579 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_580 : ∃ x w y : ℕ, 0 < y ∧ (580 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 580 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_581 : ∃ x w y : ℕ, 0 < y ∧ (581 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 581 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_582 : ∃ x w y : ℕ, 0 < y ∧ (582 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 582 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_583 : ∃ x w y : ℕ, 0 < y ∧ (583 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 583 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_584 : ∃ x w y : ℕ, 0 < y ∧ (584 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 584 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_585 : ∃ x w y : ℕ, 0 < y ∧ (585 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 585 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_586 : ∃ x w y : ℕ, 0 < y ∧ (586 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 586 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_587 : ∃ x w y : ℕ, 0 < y ∧ (587 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 587 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_588 : ∃ x w y : ℕ, 0 < y ∧ (588 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 588 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 21, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_589 : ∃ x w y : ℕ, 0 < y ∧ (589 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 589 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_590 : ∃ x w y : ℕ, 0 < y ∧ (590 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 590 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_591 : ∃ x w y : ℕ, 0 < y ∧ (591 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 591 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_592 : ∃ x w y : ℕ, 0 < y ∧ (592 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 592 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_593 : ∃ x w y : ℕ, 0 < y ∧ (593 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 593 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_594 : ∃ x w y : ℕ, 0 < y ∧ (594 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 594 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_595 : ∃ x w y : ℕ, 0 < y ∧ (595 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 595 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_596 : ∃ x w y : ℕ, 0 < y ∧ (596 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 596 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_597 : ∃ x w y : ℕ, 0 < y ∧ (597 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 597 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_598 : ∃ x w y : ℕ, 0 < y ∧ (598 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 598 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_599 : ∃ x w y : ℕ, 0 < y ∧ (599 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 599 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_600 : ∃ x w y : ℕ, 0 < y ∧ (600 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 600 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_601 : ∃ x w y : ℕ, 0 < y ∧ (601 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 601 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 18, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_602 : ∃ x w y : ℕ, 0 < y ∧ (602 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 602 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_603 : ∃ x w y : ℕ, 0 < y ∧ (603 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 603 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_604 : ∃ x w y : ℕ, 0 < y ∧ (604 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 604 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_605 : ∃ x w y : ℕ, 0 < y ∧ (605 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 605 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_606 : ∃ x w y : ℕ, 0 < y ∧ (606 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 606 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 20, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_607 : ∃ x w y : ℕ, 0 < y ∧ (607 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 607 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_608 : ∃ x w y : ℕ, 0 < y ∧ (608 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 608 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_609 : ∃ x w y : ℕ, 0 < y ∧ (609 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 609 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_610 : ∃ x w y : ℕ, 0 < y ∧ (610 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 610 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_611 : ∃ x w y : ℕ, 0 < y ∧ (611 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 611 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 4, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_612 : ∃ x w y : ℕ, 0 < y ∧ (612 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 612 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_613 : ∃ x w y : ℕ, 0 < y ∧ (613 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 613 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_614 : ∃ x w y : ℕ, 0 < y ∧ (614 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 614 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_615 : ∃ x w y : ℕ, 0 < y ∧ (615 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 615 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_616 : ∃ x w y : ℕ, 0 < y ∧ (616 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 616 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 18, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_617 : ∃ x w y : ℕ, 0 < y ∧ (617 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 617 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_618 : ∃ x w y : ℕ, 0 < y ∧ (618 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 618 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 11, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_619 : ∃ x w y : ℕ, 0 < y ∧ (619 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 619 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 15, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_620 : ∃ x w y : ℕ, 0 < y ∧ (620 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 620 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0n
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h0n
  · exact h1 n hn h

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1
