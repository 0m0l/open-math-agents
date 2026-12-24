import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 501 :=
  ⟨1, 9, 11, by norm_num⟩
private theorem exists_502 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 502 :=
  ⟨3, 11, 3, by norm_num⟩
private theorem exists_503 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 503 :=
  ⟨0, 8, 13, by norm_num⟩
private theorem exists_504 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 504 :=
  ⟨1, 8, 13, by norm_num⟩
private theorem exists_505 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 505 :=
  ⟨6, 11, 0, by norm_num⟩
private theorem exists_506 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 506 :=
  ⟨0, 11, 4, by norm_num⟩
private theorem exists_507 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 507 :=
  ⟨1, 11, 4, by norm_num⟩
private theorem exists_508 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 508 :=
  ⟨5, 2, 18, by norm_num⟩
private theorem exists_509 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 509 :=
  ⟨2, 11, 4, by norm_num⟩
private theorem exists_510 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 510 :=
  ⟨4, 9, 11, by norm_num⟩
private theorem exists_511 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 511 :=
  ⟨5, 11, 3, by norm_num⟩
private theorem exists_512 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 512 :=
  ⟨3, 11, 4, by norm_num⟩
private theorem exists_513 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 513 :=
  ⟨0, 3, 18, by norm_num⟩
private theorem exists_514 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 514 :=
  ⟨1, 3, 18, by norm_num⟩
private theorem exists_515 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 515 :=
  ⟨5, 9, 11, by norm_num⟩
private theorem exists_516 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 516 :=
  ⟨2, 3, 18, by norm_num⟩
private theorem exists_517 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 517 :=
  ⟨0, 10, 9, by norm_num⟩
private theorem exists_518 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 518 :=
  ⟨1, 10, 9, by norm_num⟩
private theorem exists_519 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 519 :=
  ⟨0, 11, 5, by norm_num⟩
private theorem exists_520 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 520 :=
  ⟨0, 6, 16, by norm_num⟩
private theorem exists_521 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 521 :=
  ⟨1, 6, 16, by norm_num⟩
private theorem exists_522 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 522 :=
  ⟨2, 11, 5, by norm_num⟩
private theorem exists_523 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 523 :=
  ⟨2, 6, 16, by norm_num⟩
private theorem exists_524 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 524 :=
  ⟨6, 8, 13, by norm_num⟩
private theorem exists_525 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 525 :=
  ⟨0, 5, 17, by norm_num⟩
private theorem exists_526 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 526 :=
  ⟨0, 7, 15, by norm_num⟩
private theorem exists_527 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 527 :=
  ⟨1, 7, 15, by norm_num⟩
private theorem exists_528 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 528 :=
  ⟨2, 5, 17, by norm_num⟩
private theorem exists_529 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 529 :=
  ⟨2, 7, 15, by norm_num⟩
private theorem exists_530 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 530 :=
  ⟨4, 6, 16, by norm_num⟩
private theorem exists_531 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 531 :=
  ⟨3, 5, 17, by norm_num⟩
private theorem exists_532 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 532 :=
  ⟨0, 0, 19, by norm_num⟩
private theorem exists_533 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 533 :=
  ⟨1, 0, 19, by norm_num⟩
private theorem exists_534 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 534 :=
  ⟨0, 9, 12, by norm_num⟩
private theorem exists_535 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 535 :=
  ⟨0, 11, 6, by norm_num⟩
private theorem exists_536 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 536 :=
  ⟨0, 1, 19, by norm_num⟩
private theorem exists_537 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 537 :=
  ⟨1, 1, 19, by norm_num⟩
private theorem exists_538 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 538 :=
  ⟨2, 11, 6, by norm_num⟩
private theorem exists_539 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 539 :=
  ⟨2, 1, 19, by norm_num⟩
private theorem exists_540 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 540 :=
  ⟨3, 9, 12, by norm_num⟩
private theorem exists_541 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 541 :=
  ⟨0, 4, 18, by norm_num⟩
private theorem exists_542 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 542 :=
  ⟨1, 4, 18, by norm_num⟩
private theorem exists_543 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 543 :=
  ⟨0, 8, 14, by norm_num⟩
private theorem exists_544 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 544 :=
  ⟨1, 8, 14, by norm_num⟩
private theorem exists_545 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 545 :=
  ⟨0, 10, 10, by norm_num⟩
private theorem exists_546 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 546 :=
  ⟨1, 10, 10, by norm_num⟩
private theorem exists_547 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 547 :=
  ⟨3, 4, 18, by norm_num⟩
private theorem exists_548 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 548 :=
  ⟨0, 2, 19, by norm_num⟩
private theorem exists_549 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 549 :=
  ⟨1, 2, 19, by norm_num⟩
private theorem exists_550 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 550 :=
  ⟨5, 11, 6, by norm_num⟩
private theorem exists_551 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 551 :=
  ⟨2, 2, 19, by norm_num⟩
private theorem exists_552 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 552 :=
  ⟨12, 6, 15, by norm_num⟩
private theorem exists_553 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 553 :=
  ⟨4, 8, 14, by norm_num⟩
private theorem exists_554 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 554 :=
  ⟨0, 11, 7, by norm_num⟩
private theorem exists_555 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 555 :=
  ⟨1, 11, 7, by norm_num⟩
private theorem exists_556 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 556 :=
  ⟨5, 4, 18, by norm_num⟩
private theorem exists_557 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 557 :=
  ⟨2, 11, 7, by norm_num⟩
private theorem exists_558 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 558 :=
  ⟨4, 2, 19, by norm_num⟩
private theorem exists_559 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 559 :=
  ⟨11, 2, 18, by norm_num⟩
private theorem exists_560 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 560 :=
  ⟨3, 11, 7, by norm_num⟩
private theorem exists_561 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 561 :=
  ⟨8, 5, 17, by norm_num⟩
private theorem exists_562 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 562 :=
  ⟨6, 4, 18, by norm_num⟩
private theorem exists_563 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 563 :=
  ⟨5, 2, 19, by norm_num⟩
private theorem exists_564 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 564 :=
  ⟨4, 11, 7, by norm_num⟩
private theorem exists_565 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 565 :=
  ⟨9, 6, 16, by norm_num⟩
private theorem exists_566 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 566 :=
  ⟨6, 10, 10, by norm_num⟩
private theorem exists_567 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 567 :=
  ⟨12, 4, 17, by norm_num⟩
private theorem exists_568 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 568 :=
  ⟨0, 3, 19, by norm_num⟩
private theorem exists_569 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 569 :=
  ⟨0, 6, 17, by norm_num⟩
private theorem exists_570 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 570 :=
  ⟨1, 6, 17, by norm_num⟩
private theorem exists_571 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 571 :=
  ⟨0, 9, 13, by norm_num⟩
private theorem exists_572 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 572 :=
  ⟨0, 7, 16, by norm_num⟩
private theorem exists_573 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 573 :=
  ⟨1, 7, 16, by norm_num⟩
private theorem exists_574 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 574 :=
  ⟨2, 9, 13, by norm_num⟩
private theorem exists_575 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 575 :=
  ⟨2, 7, 16, by norm_num⟩
private theorem exists_576 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 576 :=
  ⟨0, 10, 11, by norm_num⟩
private theorem exists_577 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 577 :=
  ⟨0, 5, 18, by norm_num⟩
private theorem exists_578 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 578 :=
  ⟨1, 5, 18, by norm_num⟩
private theorem exists_579 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 579 :=
  ⟨2, 10, 11, by norm_num⟩
private theorem exists_580 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 580 :=
  ⟨2, 5, 18, by norm_num⟩
private theorem exists_581 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 581 :=
  ⟨0, 12, 2, by norm_num⟩
private theorem exists_582 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 582 :=
  ⟨1, 12, 2, by norm_num⟩
private theorem exists_583 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 583 :=
  ⟨3, 5, 18, by norm_num⟩
private theorem exists_584 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 584 :=
  ⟨2, 12, 2, by norm_num⟩
private theorem exists_585 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 585 :=
  ⟨11, 11, 5, by norm_num⟩
private theorem exists_586 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 586 :=
  ⟨0, 8, 15, by norm_num⟩
private theorem exists_587 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 587 :=
  ⟨1, 8, 15, by norm_num⟩
private theorem exists_588 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 588 :=
  ⟨0, 12, 3, by norm_num⟩
private theorem exists_589 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 589 :=
  ⟨1, 12, 3, by norm_num⟩
private theorem exists_590 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 590 :=
  ⟨0, 0, 20, by norm_num⟩
private theorem exists_591 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 591 :=
  ⟨1, 0, 20, by norm_num⟩
private theorem exists_592 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 592 :=
  ⟨3, 8, 15, by norm_num⟩
private theorem exists_593 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 593 :=
  ⟨2, 0, 20, by norm_num⟩
private theorem exists_594 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 594 :=
  ⟨0, 1, 20, by norm_num⟩
private theorem exists_595 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 595 :=
  ⟨1, 1, 20, by norm_num⟩
private theorem exists_596 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 596 :=
  ⟨0, 4, 19, by norm_num⟩
private theorem exists_597 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 597 :=
  ⟨1, 4, 19, by norm_num⟩
private theorem exists_598 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 598 :=
  ⟨0, 12, 4, by norm_num⟩
private theorem exists_599 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 599 :=
  ⟨1, 12, 4, by norm_num⟩
private theorem exists_600 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 600 :=
  ⟨3, 1, 20, by norm_num⟩
private theorem exists_601 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 601 :=
  ⟨0, 11, 9, by norm_num⟩
private theorem exists_602 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 602 :=
  ⟨1, 11, 9, by norm_num⟩
private theorem exists_603 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 603 :=
  ⟨5, 12, 3, by norm_num⟩
private theorem exists_604 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 604 :=
  ⟨2, 11, 9, by norm_num⟩
private theorem exists_605 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 605 :=
  ⟨5, 0, 20, by norm_num⟩
private theorem exists_606 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 606 :=
  ⟨0, 2, 20, by norm_num⟩
private theorem exists_607 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 607 :=
  ⟨1, 2, 20, by norm_num⟩
private theorem exists_608 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 608 :=
  ⟨4, 12, 4, by norm_num⟩
private theorem exists_609 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 609 :=
  ⟨2, 2, 20, by norm_num⟩
private theorem exists_610 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 610 :=
  ⟨0, 10, 12, by norm_num⟩
private theorem exists_611 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 611 :=
  ⟨0, 9, 14, by norm_num⟩
private theorem exists_612 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 612 :=
  ⟨1, 9, 14, by norm_num⟩
private theorem exists_613 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 613 :=
  ⟨2, 10, 12, by norm_num⟩
private theorem exists_614 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 614 :=
  ⟨2, 9, 14, by norm_num⟩
private theorem exists_615 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 615 :=
  ⟨6, 1, 20, by norm_num⟩
private theorem exists_616 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 616 :=
  ⟨3, 10, 12, by norm_num⟩
private theorem exists_617 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 617 :=
  ⟨3, 9, 14, by norm_num⟩
private theorem exists_618 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 618 :=
  ⟨7, 0, 20, by norm_num⟩
private theorem exists_619 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 619 :=
  ⟨6, 12, 4, by norm_num⟩
private theorem exists_620 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 620 :=
  ⟨4, 10, 12, by norm_num⟩
private theorem exists_621 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 621 :=
  ⟨0, 6, 18, by norm_num⟩
private theorem exists_622 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 622 :=
  ⟨1, 6, 18, by norm_num⟩
private theorem exists_623 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 623 :=
  ⟨10, 3, 19, by norm_num⟩
private theorem exists_624 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 624 :=
  ⟨2, 6, 18, by norm_num⟩
private theorem exists_625 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 625 :=
  ⟨5, 10, 12, by norm_num⟩
private theorem exists_626 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 626 :=
  ⟨0, 3, 20, by norm_num⟩
private theorem exists_627 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 627 :=
  ⟨0, 12, 6, by norm_num⟩
private theorem exists_628 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 628 :=
  ⟨1, 12, 6, by norm_num⟩
private theorem exists_629 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 629 :=
  ⟨0, 11, 10, by norm_num⟩
private theorem exists_630 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 630 :=
  ⟨1, 11, 10, by norm_num⟩
private theorem exists_631 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 631 :=
  ⟨4, 6, 18, by norm_num⟩
private theorem exists_632 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 632 :=
  ⟨0, 5, 19, by norm_num⟩
private theorem exists_633 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 633 :=
  ⟨1, 5, 19, by norm_num⟩
private theorem exists_634 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 634 :=
  ⟨7, 2, 20, by norm_num⟩
private theorem exists_635 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 635 :=
  ⟨2, 5, 19, by norm_num⟩
private theorem exists_636 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 636 :=
  ⟨4, 3, 20, by norm_num⟩
private theorem exists_637 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 637 :=
  ⟨4, 12, 6, by norm_num⟩
private theorem exists_638 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 638 :=
  ⟨3, 5, 19, by norm_num⟩
private theorem exists_639 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 639 :=
  ⟨4, 11, 10, by norm_num⟩
private theorem exists_640 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 640 :=
  ⟨14, 11, 6, by norm_num⟩
private theorem exists_641 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 641 :=
  ⟨5, 3, 20, by norm_num⟩
private theorem exists_642 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 642 :=
  ⟨4, 5, 19, by norm_num⟩
private theorem exists_643 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 643 :=
  ⟨9, 12, 4, by norm_num⟩
private theorem exists_644 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 644 :=
  ⟨5, 11, 10, by norm_num⟩
private theorem exists_645 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 645 :=
  ⟨10, 0, 20, by norm_num⟩
private theorem exists_646 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 646 :=
  ⟨0, 12, 7, by norm_num⟩
private theorem exists_647 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 647 :=
  ⟨0, 10, 13, by norm_num⟩
private theorem exists_648 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 648 :=
  ⟨1, 10, 13, by norm_num⟩
private theorem exists_649 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 649 :=
  ⟨2, 12, 7, by norm_num⟩
private theorem exists_650 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 650 :=
  ⟨2, 10, 13, by norm_num⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626)
  exact block_626_650 n h626 hN

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 650 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1
