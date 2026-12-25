import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 621 (cases in [472, 621]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_472 (hup : 472 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 472 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hup : 473 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 473 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 464, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hup : 474 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 474 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hup : 475 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 475 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hup : 476 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 476 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hup : 477 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 477 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hup : 478 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 478 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 475, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hup : 479 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 479 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hup : 480 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 480 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 478, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (hup : 481 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 481 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 475, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hup : 482 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 482 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hup : 483 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 483 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hup : 484 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 484 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hup : 485 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 485 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hup : 486 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 486 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 485, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hup : 487 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 487 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨16, 471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hup : 488 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 488 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hup : 489 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 489 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hup : 490 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 490 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 486, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hup : 491 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 491 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 486, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hup : 492 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 492 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hup : 493 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 493 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hup : 494 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 494 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hup : 495 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 495 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hup : 496 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 496 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hup : 497 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 497 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hup : 498 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 498 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hup : 499 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 499 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 498, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hup : 500 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 500 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 498, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hup : 501 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 501 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hup : 502 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 502 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 496, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hup : 503 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 503 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hup : 504 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 504 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hup : 505 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 505 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 504, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hup : 506 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 506 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 504, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hup : 507 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 507 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hup : 508 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 508 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨19, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hup : 509 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 509 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hup : 510 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 510 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hup : 511 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 511 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 510, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hup : 512 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 512 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (hup : 513 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 513 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 510, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hup : 514 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 514 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hup : 515 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 515 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hup : 516 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 516 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 515, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hup : 517 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 517 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 516, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hup : 518 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 518 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 510, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hup : 519 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 519 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 517, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hup : 520 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 520 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hup : 521 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 521 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hup : 522 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 522 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 520, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hup : 523 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 523 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 520, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hup : 524 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 524 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hup : 525 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 525 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 524, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hup : 526 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 526 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hup : 527 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 527 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 516, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hup : 528 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 528 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (hup : 529 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 529 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hup : 530 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 530 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 528, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hup : 531 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 531 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hup : 532 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 532 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hup : 533 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 533 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hup : 534 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 534 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 532, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hup : 535 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 535 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hup : 536 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 536 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hup : 537 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 537 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 535, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hup : 538 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 538 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hup : 539 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 539 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hup : 540 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 540 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 538, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hup : 541 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 541 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 538, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hup : 542 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 542 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hup : 543 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 543 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 538, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hup : 544 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 544 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (hup : 545 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 545 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hup : 546 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 546 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 545, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hup : 547 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 547 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 546, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hup : 548 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 548 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 545, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hup : 549 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 549 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 548, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hup : 550 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 550 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 544, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hup : 551 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 551 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hup : 552 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 552 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hup : 553 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 553 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hup : 554 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 554 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 551, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hup : 555 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 555 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hup : 556 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 556 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hup : 557 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 557 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 555, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hup : 558 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 558 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 555, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hup : 559 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 559 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 558, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hup : 560 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 560 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hup : 561 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 561 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hup : 562 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 562 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hup : 563 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 563 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 560, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hup : 564 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 564 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 560, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hup : 565 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 565 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hup : 566 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 566 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 558, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hup : 567 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 567 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hup : 568 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 568 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 565, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hup : 569 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 569 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hup : 570 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 570 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hup : 571 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 571 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 565, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hup : 572 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 572 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hup : 573 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 573 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 565, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hup : 574 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 574 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hup : 575 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 575 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 573, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hup : 576 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 576 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 575, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (hup : 577 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 577 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 576, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hup : 578 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 578 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hup : 579 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 579 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hup : 580 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 580 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hup : 581 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 581 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 578, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hup : 582 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 582 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hup : 583 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 583 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 574, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hup : 584 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 584 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hup : 585 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 585 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hup : 586 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 586 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hup : 587 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 587 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hup : 588 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 588 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hup : 589 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 589 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 586, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hup : 590 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 590 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hup : 591 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 591 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 590, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hup : 592 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 592 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 585, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (hup : 593 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 593 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 590, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hup : 594 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 594 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hup : 595 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 595 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hup : 596 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 596 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 594, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hup : 597 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 597 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hup : 598 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 598 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 595, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hup : 599 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 599 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hup : 600 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 600 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (hup : 601 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 601 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hup : 602 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 602 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hup : 603 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 603 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hup : 604 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 604 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hup : 605 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 605 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hup : 606 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 606 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 604, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hup : 607 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 607 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 606, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hup : 608 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 608 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 605, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hup : 609 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 609 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 608, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hup : 610 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 610 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hup : 611 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 611 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hup : 612 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 612 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 611, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hup : 613 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 613 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hup : 614 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 614 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hup : 615 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 615 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 614, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hup : 616 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 616 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hup : 617 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 617 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hup : 618 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 618 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 615, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hup : 619 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 619 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hup : 620 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 620 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 618, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hup : 621 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 621 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_472_496 (n : ℕ) (hlo : 472 ≤ n) (hhi : n ≤ 496) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
private theorem block_497_521 (n : ℕ) (hlo : 497 ≤ n) (hhi : n ≤ 521) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
private theorem block_522_546 (n : ℕ) (hlo : 522 ≤ n) (hhi : n ≤ 546) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
private theorem block_547_571 (n : ℕ) (hlo : 547 ≤ n) (hhi : n ≤ 571) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
private theorem block_572_596 (n : ℕ) (hlo : 572 ≤ n) (hhi : n ≤ 596) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
private theorem block_597_621 (n : ℕ) (hlo : 597 ≤ n) (hhi : n ≤ 621) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0

private theorem of_range (n : ℕ) (hlo : 472 ≤ n) (hN : n ≤ 621) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 497 with h497 | h497
  · exact block_472_496 n hlo (Nat.lt_succ_iff.mp h497) h0
  rcases Nat.lt_or_ge n 522 with h522 | h522
  · exact block_497_521 n h497 (Nat.lt_succ_iff.mp h522) h0
  rcases Nat.lt_or_ge n 547 with h547 | h547
  · exact block_522_546 n h522 (Nat.lt_succ_iff.mp h547) h0
  rcases Nat.lt_or_ge n 572 with h572 | h572
  · exact block_547_571 n h547 (Nat.lt_succ_iff.mp h572) h0
  rcases Nat.lt_or_ge n 597 with h597 | h597
  · exact block_572_596 n h572 (Nat.lt_succ_iff.mp h597) h0
  exact block_597_621 n h597 hN h0

def H1 : Prop := ∀ n : ℕ, 471 < n → n ≤ 621 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 621 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 472 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 621
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
