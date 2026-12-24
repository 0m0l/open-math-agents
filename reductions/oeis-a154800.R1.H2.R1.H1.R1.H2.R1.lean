import OMAReductions.R_oeis_a154800_R1_H2_R1_H1_R1
import Mathlib

/-
  Every k with 484 < k ≤ 634 satisfies the leftover claim of oeis-a154800.R1.H2.R1.H1.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (334 < k ≤ 484).
  The leftover is every k > 634.
-/

namespace OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1

private theorem exists_485 : ∃ a b : ℕ, a + b + 1 = 485 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ a b : ℕ, a + b + 1 = 486 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ a b : ℕ, a + b + 1 = 487 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ a b : ℕ, a + b + 1 = 488 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 484, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ a b : ℕ, a + b + 1 = 489 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ a b : ℕ, a + b + 1 = 490 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ a b : ℕ, a + b + 1 = 491 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ a b : ℕ, a + b + 1 = 492 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ a b : ℕ, a + b + 1 = 493 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ a b : ℕ, a + b + 1 = 494 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 492, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ a b : ℕ, a + b + 1 = 495 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ a b : ℕ, a + b + 1 = 496 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ a b : ℕ, a + b + 1 = 497 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ a b : ℕ, a + b + 1 = 498 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ a b : ℕ, a + b + 1 = 499 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ a b : ℕ, a + b + 1 = 500 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 494, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ a b : ℕ, a + b + 1 = 501 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ a b : ℕ, a + b + 1 = 502 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ a b : ℕ, a + b + 1 = 503 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ a b : ℕ, a + b + 1 = 504 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ a b : ℕ, a + b + 1 = 505 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ a b : ℕ, a + b + 1 = 506 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ a b : ℕ, a + b + 1 = 507 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ a b : ℕ, a + b + 1 = 508 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ a b : ℕ, a + b + 1 = 509 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ a b : ℕ, a + b + 1 = 510 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ a b : ℕ, a + b + 1 = 511 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ a b : ℕ, a + b + 1 = 512 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ a b : ℕ, a + b + 1 = 513 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ a b : ℕ, a + b + 1 = 514 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ a b : ℕ, a + b + 1 = 515 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ a b : ℕ, a + b + 1 = 516 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ a b : ℕ, a + b + 1 = 517 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ a b : ℕ, a + b + 1 = 518 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ a b : ℕ, a + b + 1 = 519 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ a b : ℕ, a + b + 1 = 520 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 514, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ a b : ℕ, a + b + 1 = 521 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ a b : ℕ, a + b + 1 = 522 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ a b : ℕ, a + b + 1 = 523 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ a b : ℕ, a + b + 1 = 524 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ a b : ℕ, a + b + 1 = 525 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ a b : ℕ, a + b + 1 = 526 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ a b : ℕ, a + b + 1 = 527 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ a b : ℕ, a + b + 1 = 528 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ a b : ℕ, a + b + 1 = 529 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ a b : ℕ, a + b + 1 = 530 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ a b : ℕ, a + b + 1 = 531 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ a b : ℕ, a + b + 1 = 532 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨12, 519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ a b : ℕ, a + b + 1 = 533 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ a b : ℕ, a + b + 1 = 534 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ a b : ℕ, a + b + 1 = 535 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ a b : ℕ, a + b + 1 = 536 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ a b : ℕ, a + b + 1 = 537 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ a b : ℕ, a + b + 1 = 538 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ a b : ℕ, a + b + 1 = 539 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ a b : ℕ, a + b + 1 = 540 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ a b : ℕ, a + b + 1 = 541 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ a b : ℕ, a + b + 1 = 542 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ a b : ℕ, a + b + 1 = 543 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ a b : ℕ, a + b + 1 = 544 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ a b : ℕ, a + b + 1 = 545 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ a b : ℕ, a + b + 1 = 546 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ a b : ℕ, a + b + 1 = 547 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ a b : ℕ, a + b + 1 = 548 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ a b : ℕ, a + b + 1 = 549 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ a b : ℕ, a + b + 1 = 550 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ a b : ℕ, a + b + 1 = 551 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ a b : ℕ, a + b + 1 = 552 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ a b : ℕ, a + b + 1 = 553 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ a b : ℕ, a + b + 1 = 554 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ a b : ℕ, a + b + 1 = 555 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ a b : ℕ, a + b + 1 = 556 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ a b : ℕ, a + b + 1 = 557 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ a b : ℕ, a + b + 1 = 558 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 554, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ a b : ℕ, a + b + 1 = 559 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ a b : ℕ, a + b + 1 = 560 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ a b : ℕ, a + b + 1 = 561 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ a b : ℕ, a + b + 1 = 562 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ a b : ℕ, a + b + 1 = 563 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ a b : ℕ, a + b + 1 = 564 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ a b : ℕ, a + b + 1 = 565 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ a b : ℕ, a + b + 1 = 566 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ a b : ℕ, a + b + 1 = 567 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ a b : ℕ, a + b + 1 = 568 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 564, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ a b : ℕ, a + b + 1 = 569 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ a b : ℕ, a + b + 1 = 570 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ a b : ℕ, a + b + 1 = 571 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ a b : ℕ, a + b + 1 = 572 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ a b : ℕ, a + b + 1 = 573 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ a b : ℕ, a + b + 1 = 574 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ a b : ℕ, a + b + 1 = 575 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ a b : ℕ, a + b + 1 = 576 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ a b : ℕ, a + b + 1 = 577 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ a b : ℕ, a + b + 1 = 578 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 576, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ a b : ℕ, a + b + 1 = 579 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ a b : ℕ, a + b + 1 = 580 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ a b : ℕ, a + b + 1 = 581 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ a b : ℕ, a + b + 1 = 582 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 576, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ a b : ℕ, a + b + 1 = 583 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ a b : ℕ, a + b + 1 = 584 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ a b : ℕ, a + b + 1 = 585 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ a b : ℕ, a + b + 1 = 586 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 574, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ a b : ℕ, a + b + 1 = 587 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ a b : ℕ, a + b + 1 = 588 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ a b : ℕ, a + b + 1 = 589 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ a b : ℕ, a + b + 1 = 590 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 588, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ a b : ℕ, a + b + 1 = 591 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ a b : ℕ, a + b + 1 = 592 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ a b : ℕ, a + b + 1 = 593 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ a b : ℕ, a + b + 1 = 594 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ a b : ℕ, a + b + 1 = 595 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ a b : ℕ, a + b + 1 = 596 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ a b : ℕ, a + b + 1 = 597 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ a b : ℕ, a + b + 1 = 598 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ a b : ℕ, a + b + 1 = 599 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ a b : ℕ, a + b + 1 = 600 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 598, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ a b : ℕ, a + b + 1 = 601 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 598, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ a b : ℕ, a + b + 1 = 602 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 598, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ a b : ℕ, a + b + 1 = 603 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ a b : ℕ, a + b + 1 = 604 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ a b : ℕ, a + b + 1 = 605 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ a b : ℕ, a + b + 1 = 606 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ a b : ℕ, a + b + 1 = 607 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ a b : ℕ, a + b + 1 = 608 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ a b : ℕ, a + b + 1 = 609 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ a b : ℕ, a + b + 1 = 610 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ a b : ℕ, a + b + 1 = 611 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ a b : ℕ, a + b + 1 = 612 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ a b : ℕ, a + b + 1 = 613 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ a b : ℕ, a + b + 1 = 614 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ a b : ℕ, a + b + 1 = 615 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ a b : ℕ, a + b + 1 = 616 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ a b : ℕ, a + b + 1 = 617 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ a b : ℕ, a + b + 1 = 618 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ a b : ℕ, a + b + 1 = 619 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ a b : ℕ, a + b + 1 = 620 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ a b : ℕ, a + b + 1 = 621 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ a b : ℕ, a + b + 1 = 622 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ a b : ℕ, a + b + 1 = 623 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ a b : ℕ, a + b + 1 = 624 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ a b : ℕ, a + b + 1 = 625 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ a b : ℕ, a + b + 1 = 626 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ a b : ℕ, a + b + 1 = 627 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ a b : ℕ, a + b + 1 = 628 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 626, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ a b : ℕ, a + b + 1 = 629 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ a b : ℕ, a + b + 1 = 630 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ a b : ℕ, a + b + 1 = 631 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ a b : ℕ, a + b + 1 = 632 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ a b : ℕ, a + b + 1 = 633 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨3, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ a b : ℕ, a + b + 1 = 634 ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 632, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_485_504 (k : ℕ) (hlo : 485 ≤ k) (hhi : k ≤ 504) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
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
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
private theorem exists_block_505_524 (k : ℕ) (hlo : 505 ≤ k) (hhi : k ≤ 524) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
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
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
private theorem exists_block_525_544 (k : ℕ) (hlo : 525 ≤ k) (hhi : k ≤ 544) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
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
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
private theorem exists_block_545_564 (k : ℕ) (hlo : 545 ≤ k) (hhi : k ≤ 564) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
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
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
private theorem exists_block_565_584 (k : ℕ) (hlo : 565 ≤ k) (hhi : k ≤ 584) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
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
private theorem exists_block_585_604 (k : ℕ) (hlo : 585 ≤ k) (hhi : k ≤ 604) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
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
private theorem exists_block_605_624 (k : ℕ) (hlo : 605 ≤ k) (hhi : k ≤ 624) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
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
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
private theorem exists_block_625_634 (k : ℕ) (hlo : 625 ≤ k) (hhi : k ≤ 634) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  interval_cases k
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634

private theorem exists_of_range (k : ℕ) (hn : 484 < k) (hN : k ≤ 634) :
    ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge k 505 with h505 | h505
  · exact exists_block_485_504 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h505)
  rcases Nat.lt_or_ge k 525 with h525 | h525
  · exact exists_block_505_524 k h505 (Nat.lt_succ_iff.mp h525)
  rcases Nat.lt_or_ge k 545 with h545 | h545
  · exact exists_block_525_544 k h525 (Nat.lt_succ_iff.mp h545)
  rcases Nat.lt_or_ge k 565 with h565 | h565
  · exact exists_block_545_564 k h545 (Nat.lt_succ_iff.mp h565)
  rcases Nat.lt_or_ge k 585 with h585 | h585
  · exact exists_block_565_584 k h565 (Nat.lt_succ_iff.mp h585)
  rcases Nat.lt_or_ge k 605 with h605 | h605
  · exact exists_block_585_604 k h585 (Nat.lt_succ_iff.mp h605)
  rcases Nat.lt_or_ge k 625 with h625 | h625
  · exact exists_block_605_624 k h605 (Nat.lt_succ_iff.mp h625)
  exact exists_block_625_634 k h625 hN

def H1 : Prop :=
  ∀ k : ℕ, 484 < k → k ≤ 634 → ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, 634 < k → ∃ a b : ℕ, a + b + 1 = k ∧ (6 * a + 1).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 634 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1
