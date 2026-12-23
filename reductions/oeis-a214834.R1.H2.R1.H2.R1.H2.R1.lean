import OMAReductions.R_oeis_a214834_R1_H2_R1_H2_R1
import Mathlib

/-
  Every k with 500 < k ≤ 650 satisfies the leftover claim of oeis-a214834.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (350 < k ≤ 500).
  The leftover is every k > 650.
-/

namespace OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 : (0 < 501 → ∃ i j : ℕ, i + j + 1 = 501 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 500, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : (0 < 502 → ∃ i j : ℕ, i + j + 1 = 502 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 500, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : (0 < 503 → ∃ i j : ℕ, i + j + 1 = 503 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : (0 < 504 → ∃ i j : ℕ, i + j + 1 = 504 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : (0 < 505 → ∃ i j : ℕ, i + j + 1 = 505 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : (0 < 506 → ∃ i j : ℕ, i + j + 1 = 506 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 500, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : (0 < 507 → ∃ i j : ℕ, i + j + 1 = 507 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : (0 < 508 → ∃ i j : ℕ, i + j + 1 = 508 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : (0 < 509 → ∃ i j : ℕ, i + j + 1 = 509 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : (0 < 510 → ∃ i j : ℕ, i + j + 1 = 510 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : (0 < 511 → ∃ i j : ℕ, i + j + 1 = 511 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : (0 < 512 → ∃ i j : ℕ, i + j + 1 = 512 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : (0 < 513 → ∃ i j : ℕ, i + j + 1 = 513 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : (0 < 514 → ∃ i j : ℕ, i + j + 1 = 514 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : (0 < 515 → ∃ i j : ℕ, i + j + 1 = 515 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : (0 < 516 → ∃ i j : ℕ, i + j + 1 = 516 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : (0 < 517 → ∃ i j : ℕ, i + j + 1 = 517 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : (0 < 518 → ∃ i j : ℕ, i + j + 1 = 518 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : (0 < 519 → ∃ i j : ℕ, i + j + 1 = 519 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨16, 502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : (0 < 520 → ∃ i j : ℕ, i + j + 1 = 520 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : (0 < 521 → ∃ i j : ℕ, i + j + 1 = 521 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 520, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : (0 < 522 → ∃ i j : ℕ, i + j + 1 = 522 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : (0 < 523 → ∃ i j : ℕ, i + j + 1 = 523 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : (0 < 524 → ∃ i j : ℕ, i + j + 1 = 524 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : (0 < 525 → ∃ i j : ℕ, i + j + 1 = 525 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 524, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : (0 < 526 → ∃ i j : ℕ, i + j + 1 = 526 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 524, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : (0 < 527 → ∃ i j : ℕ, i + j + 1 = 527 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 524, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : (0 < 528 → ∃ i j : ℕ, i + j + 1 = 528 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : (0 < 529 → ∃ i j : ℕ, i + j + 1 = 529 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : (0 < 530 → ∃ i j : ℕ, i + j + 1 = 530 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : (0 < 531 → ∃ i j : ℕ, i + j + 1 = 531 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 520, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : (0 < 532 → ∃ i j : ℕ, i + j + 1 = 532 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : (0 < 533 → ∃ i j : ℕ, i + j + 1 = 533 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 532, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : (0 < 534 → ∃ i j : ℕ, i + j + 1 = 534 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 532, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : (0 < 535 → ∃ i j : ℕ, i + j + 1 = 535 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 532, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : (0 < 536 → ∃ i j : ℕ, i + j + 1 = 536 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : (0 < 537 → ∃ i j : ℕ, i + j + 1 = 537 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : (0 < 538 → ∃ i j : ℕ, i + j + 1 = 538 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : (0 < 539 → ∃ i j : ℕ, i + j + 1 = 539 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : (0 < 540 → ∃ i j : ℕ, i + j + 1 = 540 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : (0 < 541 → ∃ i j : ℕ, i + j + 1 = 541 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : (0 < 542 → ∃ i j : ℕ, i + j + 1 = 542 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : (0 < 543 → ∃ i j : ℕ, i + j + 1 = 543 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : (0 < 544 → ∃ i j : ℕ, i + j + 1 = 544 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 532, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : (0 < 545 → ∃ i j : ℕ, i + j + 1 = 545 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 544, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : (0 < 546 → ∃ i j : ℕ, i + j + 1 = 546 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 544, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : (0 < 547 → ∃ i j : ℕ, i + j + 1 = 547 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 544, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : (0 < 548 → ∃ i j : ℕ, i + j + 1 = 548 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨20, 527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : (0 < 549 → ∃ i j : ℕ, i + j + 1 = 549 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 544, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : (0 < 550 → ∃ i j : ℕ, i + j + 1 = 550 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 544, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : (0 < 551 → ∃ i j : ℕ, i + j + 1 = 551 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 550, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : (0 < 552 → ∃ i j : ℕ, i + j + 1 = 552 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : (0 < 553 → ∃ i j : ℕ, i + j + 1 = 553 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : (0 < 554 → ∃ i j : ℕ, i + j + 1 = 554 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : (0 < 555 → ∃ i j : ℕ, i + j + 1 = 555 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 550, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : (0 < 556 → ∃ i j : ℕ, i + j + 1 = 556 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : (0 < 557 → ∃ i j : ℕ, i + j + 1 = 557 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : (0 < 558 → ∃ i j : ℕ, i + j + 1 = 558 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 550, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : (0 < 559 → ∃ i j : ℕ, i + j + 1 = 559 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : (0 < 560 → ∃ i j : ℕ, i + j + 1 = 560 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : (0 < 561 → ∃ i j : ℕ, i + j + 1 = 561 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 560, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : (0 < 562 → ∃ i j : ℕ, i + j + 1 = 562 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 560, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : (0 < 563 → ∃ i j : ℕ, i + j + 1 = 563 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : (0 < 564 → ∃ i j : ℕ, i + j + 1 = 564 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : (0 < 565 → ∃ i j : ℕ, i + j + 1 = 565 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : (0 < 566 → ∃ i j : ℕ, i + j + 1 = 566 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 560, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : (0 < 567 → ∃ i j : ℕ, i + j + 1 = 567 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : (0 < 568 → ∃ i j : ℕ, i + j + 1 = 568 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : (0 < 569 → ∃ i j : ℕ, i + j + 1 = 569 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : (0 < 570 → ∃ i j : ℕ, i + j + 1 = 570 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : (0 < 571 → ∃ i j : ℕ, i + j + 1 = 571 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : (0 < 572 → ∃ i j : ℕ, i + j + 1 = 572 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : (0 < 573 → ∃ i j : ℕ, i + j + 1 = 573 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : (0 < 574 → ∃ i j : ℕ, i + j + 1 = 574 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : (0 < 575 → ∃ i j : ℕ, i + j + 1 = 575 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 560, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : (0 < 576 → ∃ i j : ℕ, i + j + 1 = 576 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : (0 < 577 → ∃ i j : ℕ, i + j + 1 = 577 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : (0 < 578 → ∃ i j : ℕ, i + j + 1 = 578 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : (0 < 579 → ∃ i j : ℕ, i + j + 1 = 579 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : (0 < 580 → ∃ i j : ℕ, i + j + 1 = 580 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : (0 < 581 → ∃ i j : ℕ, i + j + 1 = 581 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : (0 < 582 → ∃ i j : ℕ, i + j + 1 = 582 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : (0 < 583 → ∃ i j : ℕ, i + j + 1 = 583 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : (0 < 584 → ∃ i j : ℕ, i + j + 1 = 584 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨17, 566, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : (0 < 585 → ∃ i j : ℕ, i + j + 1 = 585 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 584, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : (0 < 586 → ∃ i j : ℕ, i + j + 1 = 586 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 584, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : (0 < 587 → ∃ i j : ℕ, i + j + 1 = 587 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 586, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : (0 < 588 → ∃ i j : ℕ, i + j + 1 = 588 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : (0 < 589 → ∃ i j : ℕ, i + j + 1 = 589 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : (0 < 590 → ∃ i j : ℕ, i + j + 1 = 590 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : (0 < 591 → ∃ i j : ℕ, i + j + 1 = 591 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 586, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : (0 < 592 → ∃ i j : ℕ, i + j + 1 = 592 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : (0 < 593 → ∃ i j : ℕ, i + j + 1 = 593 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : (0 < 594 → ∃ i j : ℕ, i + j + 1 = 594 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : (0 < 595 → ∃ i j : ℕ, i + j + 1 = 595 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : (0 < 596 → ∃ i j : ℕ, i + j + 1 = 596 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 595, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : (0 < 597 → ∃ i j : ℕ, i + j + 1 = 597 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 595, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : (0 < 598 → ∃ i j : ℕ, i + j + 1 = 598 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 595, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : (0 < 599 → ∃ i j : ℕ, i + j + 1 = 599 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : (0 < 600 → ∃ i j : ℕ, i + j + 1 = 600 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : (0 < 601 → ∃ i j : ℕ, i + j + 1 = 601 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : (0 < 602 → ∃ i j : ℕ, i + j + 1 = 602 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : (0 < 603 → ∃ i j : ℕ, i + j + 1 = 603 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : (0 < 604 → ∃ i j : ℕ, i + j + 1 = 604 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : (0 < 605 → ∃ i j : ℕ, i + j + 1 = 605 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : (0 < 606 → ∃ i j : ℕ, i + j + 1 = 606 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : (0 < 607 → ∃ i j : ℕ, i + j + 1 = 607 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : (0 < 608 → ∃ i j : ℕ, i + j + 1 = 608 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : (0 < 609 → ∃ i j : ℕ, i + j + 1 = 609 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨16, 592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : (0 < 610 → ∃ i j : ℕ, i + j + 1 = 610 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : (0 < 611 → ∃ i j : ℕ, i + j + 1 = 611 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 605, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : (0 < 612 → ∃ i j : ℕ, i + j + 1 = 612 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : (0 < 613 → ∃ i j : ℕ, i + j + 1 = 613 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : (0 < 614 → ∃ i j : ℕ, i + j + 1 = 614 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : (0 < 615 → ∃ i j : ℕ, i + j + 1 = 615 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : (0 < 616 → ∃ i j : ℕ, i + j + 1 = 616 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : (0 < 617 → ∃ i j : ℕ, i + j + 1 = 617 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : (0 < 618 → ∃ i j : ℕ, i + j + 1 = 618 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : (0 < 619 → ∃ i j : ℕ, i + j + 1 = 619 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : (0 < 620 → ∃ i j : ℕ, i + j + 1 = 620 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : (0 < 621 → ∃ i j : ℕ, i + j + 1 = 621 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : (0 < 622 → ∃ i j : ℕ, i + j + 1 = 622 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : (0 < 623 → ∃ i j : ℕ, i + j + 1 = 623 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : (0 < 624 → ∃ i j : ℕ, i + j + 1 = 624 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : (0 < 625 → ∃ i j : ℕ, i + j + 1 = 625 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : (0 < 626 → ∃ i j : ℕ, i + j + 1 = 626 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 625, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : (0 < 627 → ∃ i j : ℕ, i + j + 1 = 627 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 625, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : (0 < 628 → ∃ i j : ℕ, i + j + 1 = 628 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 625, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : (0 < 629 → ∃ i j : ℕ, i + j + 1 = 629 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : (0 < 630 → ∃ i j : ℕ, i + j + 1 = 630 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 625, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : (0 < 631 → ∃ i j : ℕ, i + j + 1 = 631 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 625, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : (0 < 632 → ∃ i j : ℕ, i + j + 1 = 632 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨17, 614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : (0 < 633 → ∃ i j : ℕ, i + j + 1 = 633 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 632, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : (0 < 634 → ∃ i j : ℕ, i + j + 1 = 634 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 632, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : (0 < 635 → ∃ i j : ℕ, i + j + 1 = 635 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 634, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : (0 < 636 → ∃ i j : ℕ, i + j + 1 = 636 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 635, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : (0 < 637 → ∃ i j : ℕ, i + j + 1 = 637 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 635, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : (0 < 638 → ∃ i j : ℕ, i + j + 1 = 638 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : (0 < 639 → ∃ i j : ℕ, i + j + 1 = 639 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : (0 < 640 → ∃ i j : ℕ, i + j + 1 = 640 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : (0 < 641 → ∃ i j : ℕ, i + j + 1 = 641 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 635, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : (0 < 642 → ∃ i j : ℕ, i + j + 1 = 642 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : (0 < 643 → ∃ i j : ℕ, i + j + 1 = 643 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : (0 < 644 → ∃ i j : ℕ, i + j + 1 = 644 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 632, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : (0 < 645 → ∃ i j : ℕ, i + j + 1 = 645 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 644, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : (0 < 646 → ∃ i j : ℕ, i + j + 1 = 646 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 644, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : (0 < 647 → ∃ i j : ℕ, i + j + 1 = 647 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 644, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : (0 < 648 → ∃ i j : ℕ, i + j + 1 = 648 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : (0 < 649 → ∃ i j : ℕ, i + j + 1 = 649 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : (0 < 650 → ∃ i j : ℕ, i + j + 1 = 650 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_501_520 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 520) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_521_540 (k : ℕ) (hlo : 521 ≤ k) (hhi : k ≤ 540) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_541_560 (k : ℕ) (hlo : 541 ≤ k) (hhi : k ≤ 560) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_561_580 (k : ℕ) (hlo : 561 ≤ k) (hhi : k ≤ 580) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
private theorem exists_block_581_600 (k : ℕ) (hlo : 581 ≤ k) (hhi : k ≤ 600) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_601_620 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 620) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_621_640 (k : ℕ) (hlo : 621 ≤ k) (hhi : k ≤ 640) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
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
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
private theorem exists_block_641_650 (k : ℕ) (hlo : 641 ≤ k) (hhi : k ≤ 650) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 500 < k) (hN : k ≤ 650) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  rcases Nat.lt_or_ge k 521 with h521 | h521
  · exact exists_block_501_520 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge k 541 with h541 | h541
  · exact exists_block_521_540 k h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge k 561 with h561 | h561
  · exact exists_block_541_560 k h541 (Nat.lt_succ_iff.mp h561)
  rcases Nat.lt_or_ge k 581 with h581 | h581
  · exact exists_block_561_580 k h561 (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge k 601 with h601 | h601
  · exact exists_block_581_600 k h581 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge k 621 with h621 | h621
  · exact exists_block_601_620 k h601 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge k 641 with h641 | h641
  · exact exists_block_621_640 k h621 (Nat.lt_succ_iff.mp h641)
  exact exists_block_641_650 k h641 hN

def H1 : Prop :=
  ∀ k : ℕ, 500 < k → k ≤ 650 → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 650 < k → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a214834_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 650 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1
