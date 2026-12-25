import OMAReductions.R_oeis_a154800_R1_H2_R1_H3_R1
import Mathlib

/-
  Every k with 483 < k ≤ 633 satisfies the leftover claim H2 of oeis-a154800.R1.H2.R1.H3.R1, by explicit witnesses.
  The leftover is every k > 633.
-/

namespace OMA.R_oeis_a154800_R1_H2_R1_H3_R1_H2_R1

private theorem exists_484 (hnp : ¬ (6 * 484 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 484 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hnp : ¬ (6 * 485 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 485 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hnp : ¬ (6 * 486 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 486 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 486 + 1).Prime) hnp
private theorem exists_487 (hnp : ¬ (6 * 487 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 487 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hnp : ¬ (6 * 488 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 488 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hnp : ¬ (6 * 489 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 489 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hnp : ¬ (6 * 490 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 490 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hnp : ¬ (6 * 491 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 491 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hnp : ¬ (6 * 492 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 492 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 492 + 1).Prime) hnp
private theorem exists_493 (hnp : ¬ (6 * 493 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 493 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 492, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hnp : ¬ (6 * 494 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 494 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hnp : ¬ (6 * 495 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 495 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 495 + 1).Prime) hnp
private theorem exists_496 (hnp : ¬ (6 * 496 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 496 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hnp : ¬ (6 * 497 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 497 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hnp : ¬ (6 * 498 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 498 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hnp : ¬ (6 * 499 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 499 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hnp : ¬ (6 * 500 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 500 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 500 + 1).Prime) hnp
private theorem exists_501 (hnp : ¬ (6 * 501 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 501 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hnp : ¬ (6 * 502 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 502 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hnp : ¬ (6 * 503 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 503 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 503 + 1).Prime) hnp
private theorem exists_504 (hnp : ¬ (6 * 504 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 504 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hnp : ¬ (6 * 505 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 505 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hnp : ¬ (6 * 506 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 506 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 506 + 1).Prime) hnp
private theorem exists_507 (hnp : ¬ (6 * 507 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 507 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hnp : ¬ (6 * 508 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 508 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 508 + 1).Prime) hnp
private theorem exists_509 (hnp : ¬ (6 * 509 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 509 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 506, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hnp : ¬ (6 * 510 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 510 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 510 + 1).Prime) hnp
private theorem exists_511 (hnp : ¬ (6 * 511 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 511 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 511 + 1).Prime) hnp
private theorem exists_512 (hnp : ¬ (6 * 512 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 512 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨8, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (hnp : ¬ (6 * 513 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 513 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 513 + 1).Prime) hnp
private theorem exists_514 (hnp : ¬ (6 * 514 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 514 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hnp : ¬ (6 * 515 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 515 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hnp : ¬ (6 * 516 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 516 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hnp : ¬ (6 * 517 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 517 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hnp : ¬ (6 * 518 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 518 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 518 + 1).Prime) hnp
private theorem exists_519 (hnp : ¬ (6 * 519 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 519 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 514, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hnp : ¬ (6 * 520 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 520 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 520 + 1).Prime) hnp
private theorem exists_521 (hnp : ¬ (6 * 521 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 521 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hnp : ¬ (6 * 522 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 522 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hnp : ¬ (6 * 523 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 523 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hnp : ¬ (6 * 524 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 524 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hnp : ¬ (6 * 525 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 525 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hnp : ¬ (6 * 526 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 526 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hnp : ¬ (6 * 527 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 527 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 527 + 1).Prime) hnp
private theorem exists_528 (hnp : ¬ (6 * 528 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 528 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 528 + 1).Prime) hnp
private theorem exists_529 (hnp : ¬ (6 * 529 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 529 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 527, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hnp : ¬ (6 * 530 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 530 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 530 + 1).Prime) hnp
private theorem exists_531 (hnp : ¬ (6 * 531 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 531 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 531 + 1).Prime) hnp
private theorem exists_532 (hnp : ¬ (6 * 532 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 532 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hnp : ¬ (6 * 533 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 533 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hnp : ¬ (6 * 534 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 534 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 533, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hnp : ¬ (6 * 535 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 535 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 534, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hnp : ¬ (6 * 536 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 536 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 536 + 1).Prime) hnp
private theorem exists_537 (hnp : ¬ (6 * 537 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 537 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hnp : ¬ (6 * 538 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 538 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 538 + 1).Prime) hnp
private theorem exists_539 (hnp : ¬ (6 * 539 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 539 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hnp : ¬ (6 * 540 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 540 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hnp : ¬ (6 * 541 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 541 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 536, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hnp : ¬ (6 * 542 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 542 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 542 + 1).Prime) hnp
private theorem exists_543 (hnp : ¬ (6 * 543 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 543 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 543 + 1).Prime) hnp
private theorem exists_544 (hnp : ¬ (6 * 544 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 544 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (hnp : ¬ (6 * 545 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 545 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 545 + 1).Prime) hnp
private theorem exists_546 (hnp : ¬ (6 * 546 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 546 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hnp : ¬ (6 * 547 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 547 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hnp : ¬ (6 * 548 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 548 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hnp : ¬ (6 * 549 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 549 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 542, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hnp : ¬ (6 * 550 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 550 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 550 + 1).Prime) hnp
private theorem exists_551 (hnp : ¬ (6 * 551 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 551 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 551 + 1).Prime) hnp
private theorem exists_552 (hnp : ¬ (6 * 552 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 552 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 552 + 1).Prime) hnp
private theorem exists_553 (hnp : ¬ (6 * 553 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 553 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 553 + 1).Prime) hnp
private theorem exists_554 (hnp : ¬ (6 * 554 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 554 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hnp : ¬ (6 * 555 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 555 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 555 + 1).Prime) hnp
private theorem exists_556 (hnp : ¬ (6 * 556 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 556 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hnp : ¬ (6 * 557 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 557 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 557 + 1).Prime) hnp
private theorem exists_558 (hnp : ¬ (6 * 558 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 558 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hnp : ¬ (6 * 559 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 559 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hnp : ¬ (6 * 560 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 560 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 560 + 1).Prime) hnp
private theorem exists_561 (hnp : ¬ (6 * 561 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 561 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hnp : ¬ (6 * 562 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 562 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 562 + 1).Prime) hnp
private theorem exists_563 (hnp : ¬ (6 * 563 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 563 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hnp : ¬ (6 * 564 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 564 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hnp : ¬ (6 * 565 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 565 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 565 + 1).Prime) hnp
private theorem exists_566 (hnp : ¬ (6 * 566 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 566 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hnp : ¬ (6 * 567 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 567 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 564, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hnp : ¬ (6 * 568 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 568 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hnp : ¬ (6 * 569 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 569 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hnp : ¬ (6 * 570 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 570 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hnp : ¬ (6 * 571 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 571 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hnp : ¬ (6 * 572 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 572 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 572 + 1).Prime) hnp
private theorem exists_573 (hnp : ¬ (6 * 573 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 573 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 568, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hnp : ¬ (6 * 574 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 574 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hnp : ¬ (6 * 575 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 575 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 574, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hnp : ¬ (6 * 576 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 576 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 576 + 1).Prime) hnp
private theorem exists_577 (hnp : ¬ (6 * 577 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 577 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 577 + 1).Prime) hnp
private theorem exists_578 (hnp : ¬ (6 * 578 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 578 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 578 + 1).Prime) hnp
private theorem exists_579 (hnp : ¬ (6 * 579 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 579 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hnp : ¬ (6 * 580 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 580 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hnp : ¬ (6 * 581 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 581 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hnp : ¬ (6 * 582 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 582 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hnp : ¬ (6 * 583 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 583 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 583 + 1).Prime) hnp
private theorem exists_584 (hnp : ¬ (6 * 584 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 584 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hnp : ¬ (6 * 585 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 585 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 585 + 1).Prime) hnp
private theorem exists_586 (hnp : ¬ (6 * 586 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 586 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 586 + 1).Prime) hnp
private theorem exists_587 (hnp : ¬ (6 * 587 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 587 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 577, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hnp : ¬ (6 * 588 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 588 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 588 + 1).Prime) hnp
private theorem exists_589 (hnp : ¬ (6 * 589 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 589 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 588, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hnp : ¬ (6 * 590 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 590 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 590 + 1).Prime) hnp
private theorem exists_591 (hnp : ¬ (6 * 591 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 591 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 591 + 1).Prime) hnp
private theorem exists_592 (hnp : ¬ (6 * 592 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 592 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 589, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (hnp : ¬ (6 * 593 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 593 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 593 + 1).Prime) hnp
private theorem exists_594 (hnp : ¬ (6 * 594 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 594 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hnp : ¬ (6 * 595 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 595 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 595 + 1).Prime) hnp
private theorem exists_596 (hnp : ¬ (6 * 596 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 596 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 592, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hnp : ¬ (6 * 597 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 597 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 597 + 1).Prime) hnp
private theorem exists_598 (hnp : ¬ (6 * 598 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 598 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hnp : ¬ (6 * 599 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 599 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hnp : ¬ (6 * 600 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 600 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 598, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (hnp : ¬ (6 * 601 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 601 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 601 + 1).Prime) hnp
private theorem exists_602 (hnp : ¬ (6 * 602 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 602 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 602 + 1).Prime) hnp
private theorem exists_603 (hnp : ¬ (6 * 603 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 603 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hnp : ¬ (6 * 604 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 604 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hnp : ¬ (6 * 605 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 605 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 605 + 1).Prime) hnp
private theorem exists_606 (hnp : ¬ (6 * 606 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 606 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 606 + 1).Prime) hnp
private theorem exists_607 (hnp : ¬ (6 * 607 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 607 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 607 + 1).Prime) hnp
private theorem exists_608 (hnp : ¬ (6 * 608 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 608 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 603, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hnp : ¬ (6 * 609 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 609 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 602, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hnp : ¬ (6 * 610 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 610 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hnp : ¬ (6 * 611 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 611 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hnp : ¬ (6 * 612 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 612 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 612 + 1).Prime) hnp
private theorem exists_613 (hnp : ¬ (6 * 613 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 613 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hnp : ¬ (6 * 614 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 614 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 612, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hnp : ¬ (6 * 615 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 615 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 615 + 1).Prime) hnp
private theorem exists_616 (hnp : ¬ (6 * 616 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 616 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 616 + 1).Prime) hnp
private theorem exists_617 (hnp : ¬ (6 * 617 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 617 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hnp : ¬ (6 * 618 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 618 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 618 + 1).Prime) hnp
private theorem exists_619 (hnp : ¬ (6 * 619 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 619 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hnp : ¬ (6 * 620 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 620 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hnp : ¬ (6 * 621 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 621 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 621 + 1).Prime) hnp
private theorem exists_622 (hnp : ¬ (6 * 622 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 622 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 622 + 1).Prime) hnp
private theorem exists_623 (hnp : ¬ (6 * 623 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 623 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 623 + 1).Prime) hnp
private theorem exists_624 (hnp : ¬ (6 * 624 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 624 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hnp : ¬ (6 * 625 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 625 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨8, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hnp : ¬ (6 * 626 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 626 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hnp : ¬ (6 * 627 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 627 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 626, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hnp : ¬ (6 * 628 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 628 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 628 + 1).Prime) hnp
private theorem exists_629 (hnp : ¬ (6 * 629 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 629 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hnp : ¬ (6 * 630 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 630 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hnp : ¬ (6 * 631 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 631 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hnp : ¬ (6 * 632 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 632 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num : (6 * 632 + 1).Prime) hnp
private theorem exists_633 (hnp : ¬ (6 * 633 + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = 633 ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 632, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_484_503 (k : ℕ) (hlo : 484 ≤ k) (hhi : k ≤ 503) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_484 hnp
  · exact exists_485 hnp
  · exact exists_486 hnp
  · exact exists_487 hnp
  · exact exists_488 hnp
  · exact exists_489 hnp
  · exact exists_490 hnp
  · exact exists_491 hnp
  · exact exists_492 hnp
  · exact exists_493 hnp
  · exact exists_494 hnp
  · exact exists_495 hnp
  · exact exists_496 hnp
  · exact exists_497 hnp
  · exact exists_498 hnp
  · exact exists_499 hnp
  · exact exists_500 hnp
  · exact exists_501 hnp
  · exact exists_502 hnp
  · exact exists_503 hnp
private theorem exists_block_504_523 (k : ℕ) (hlo : 504 ≤ k) (hhi : k ≤ 523) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_504 hnp
  · exact exists_505 hnp
  · exact exists_506 hnp
  · exact exists_507 hnp
  · exact exists_508 hnp
  · exact exists_509 hnp
  · exact exists_510 hnp
  · exact exists_511 hnp
  · exact exists_512 hnp
  · exact exists_513 hnp
  · exact exists_514 hnp
  · exact exists_515 hnp
  · exact exists_516 hnp
  · exact exists_517 hnp
  · exact exists_518 hnp
  · exact exists_519 hnp
  · exact exists_520 hnp
  · exact exists_521 hnp
  · exact exists_522 hnp
  · exact exists_523 hnp
private theorem exists_block_524_543 (k : ℕ) (hlo : 524 ≤ k) (hhi : k ≤ 543) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_524 hnp
  · exact exists_525 hnp
  · exact exists_526 hnp
  · exact exists_527 hnp
  · exact exists_528 hnp
  · exact exists_529 hnp
  · exact exists_530 hnp
  · exact exists_531 hnp
  · exact exists_532 hnp
  · exact exists_533 hnp
  · exact exists_534 hnp
  · exact exists_535 hnp
  · exact exists_536 hnp
  · exact exists_537 hnp
  · exact exists_538 hnp
  · exact exists_539 hnp
  · exact exists_540 hnp
  · exact exists_541 hnp
  · exact exists_542 hnp
  · exact exists_543 hnp
private theorem exists_block_544_563 (k : ℕ) (hlo : 544 ≤ k) (hhi : k ≤ 563) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_544 hnp
  · exact exists_545 hnp
  · exact exists_546 hnp
  · exact exists_547 hnp
  · exact exists_548 hnp
  · exact exists_549 hnp
  · exact exists_550 hnp
  · exact exists_551 hnp
  · exact exists_552 hnp
  · exact exists_553 hnp
  · exact exists_554 hnp
  · exact exists_555 hnp
  · exact exists_556 hnp
  · exact exists_557 hnp
  · exact exists_558 hnp
  · exact exists_559 hnp
  · exact exists_560 hnp
  · exact exists_561 hnp
  · exact exists_562 hnp
  · exact exists_563 hnp
private theorem exists_block_564_583 (k : ℕ) (hlo : 564 ≤ k) (hhi : k ≤ 583) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_564 hnp
  · exact exists_565 hnp
  · exact exists_566 hnp
  · exact exists_567 hnp
  · exact exists_568 hnp
  · exact exists_569 hnp
  · exact exists_570 hnp
  · exact exists_571 hnp
  · exact exists_572 hnp
  · exact exists_573 hnp
  · exact exists_574 hnp
  · exact exists_575 hnp
  · exact exists_576 hnp
  · exact exists_577 hnp
  · exact exists_578 hnp
  · exact exists_579 hnp
  · exact exists_580 hnp
  · exact exists_581 hnp
  · exact exists_582 hnp
  · exact exists_583 hnp
private theorem exists_block_584_603 (k : ℕ) (hlo : 584 ≤ k) (hhi : k ≤ 603) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_584 hnp
  · exact exists_585 hnp
  · exact exists_586 hnp
  · exact exists_587 hnp
  · exact exists_588 hnp
  · exact exists_589 hnp
  · exact exists_590 hnp
  · exact exists_591 hnp
  · exact exists_592 hnp
  · exact exists_593 hnp
  · exact exists_594 hnp
  · exact exists_595 hnp
  · exact exists_596 hnp
  · exact exists_597 hnp
  · exact exists_598 hnp
  · exact exists_599 hnp
  · exact exists_600 hnp
  · exact exists_601 hnp
  · exact exists_602 hnp
  · exact exists_603 hnp
private theorem exists_block_604_623 (k : ℕ) (hlo : 604 ≤ k) (hhi : k ≤ 623) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_604 hnp
  · exact exists_605 hnp
  · exact exists_606 hnp
  · exact exists_607 hnp
  · exact exists_608 hnp
  · exact exists_609 hnp
  · exact exists_610 hnp
  · exact exists_611 hnp
  · exact exists_612 hnp
  · exact exists_613 hnp
  · exact exists_614 hnp
  · exact exists_615 hnp
  · exact exists_616 hnp
  · exact exists_617 hnp
  · exact exists_618 hnp
  · exact exists_619 hnp
  · exact exists_620 hnp
  · exact exists_621 hnp
  · exact exists_622 hnp
  · exact exists_623 hnp
private theorem exists_block_624_633 (k : ℕ) (hlo : 624 ≤ k) (hhi : k ≤ 633) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_624 hnp
  · exact exists_625 hnp
  · exact exists_626 hnp
  · exact exists_627 hnp
  · exact exists_628 hnp
  · exact exists_629 hnp
  · exact exists_630 hnp
  · exact exists_631 hnp
  · exact exists_632 hnp
  · exact exists_633 hnp

private theorem exists_of_range (k : ℕ) (hn : 483 < k) (hN : k ≤ 633) (hnp : ¬ (6 * k + 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge k 504 with h504 | h504
  · exact exists_block_484_503 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h504) hnp
  rcases Nat.lt_or_ge k 524 with h524 | h524
  · exact exists_block_504_523 k h504 (Nat.lt_succ_iff.mp h524) hnp
  rcases Nat.lt_or_ge k 544 with h544 | h544
  · exact exists_block_524_543 k h524 (Nat.lt_succ_iff.mp h544) hnp
  rcases Nat.lt_or_ge k 564 with h564 | h564
  · exact exists_block_544_563 k h544 (Nat.lt_succ_iff.mp h564) hnp
  rcases Nat.lt_or_ge k 584 with h584 | h584
  · exact exists_block_564_583 k h564 (Nat.lt_succ_iff.mp h584) hnp
  rcases Nat.lt_or_ge k 604 with h604 | h604
  · exact exists_block_584_603 k h584 (Nat.lt_succ_iff.mp h604) hnp
  rcases Nat.lt_or_ge k 624 with h624 | h624
  · exact exists_block_604_623 k h604 (Nat.lt_succ_iff.mp h624) hnp
  exact exists_block_624_633 k h624 hN hnp

def H1 : Prop :=
  ∀ k : ℕ, 483 < k → k ≤ 633 → ¬ (6 * k + 1).Prime →
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 633 < k → ¬ (6 * k + 1).Prime →
    ∃ a b : ℕ, a < b ∧ a + b + 1 = k ∧ (6 * a + 5).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro k hn hN hnp
  exact exists_of_range k hn hN hnp

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hn hnp
  rcases Nat.lt_or_ge 633 k with h | h
  · exact h2 k h hnp
  · exact h1 k hn h hnp

end OMA.R_oeis_a154800_R1_H2_R1_H3_R1_H2_R1
