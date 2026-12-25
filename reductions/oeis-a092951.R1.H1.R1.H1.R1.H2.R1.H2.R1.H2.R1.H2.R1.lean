import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (he : 501 % 2 = 0) (hc : ¬ Nat.Prime (2 * 501 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 501 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 501 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_502 (he : 502 % 2 = 0) (hc : ¬ Nat.Prime (2 * 502 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 502 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 502 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : 503 % 2 = 0) (hc : ¬ Nat.Prime (2 * 503 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 503 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 503 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_504 (he : 504 % 2 = 0) (hc : ¬ Nat.Prime (2 * 504 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 504 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 504 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_505 (he : 505 % 2 = 0) (hc : ¬ Nat.Prime (2 * 505 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 505 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 505 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_506 (he : 506 % 2 = 0) (hc : ¬ Nat.Prime (2 * 506 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 506 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 506 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_507 (he : 507 % 2 = 0) (hc : ¬ Nat.Prime (2 * 507 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 507 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 507 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_508 (he : 508 % 2 = 0) (hc : ¬ Nat.Prime (2 * 508 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 508 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 508 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : 509 % 2 = 0) (hc : ¬ Nat.Prime (2 * 509 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 509 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 509 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_510 (he : 510 % 2 = 0) (hc : ¬ Nat.Prime (2 * 510 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 510 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 510 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_511 (he : 511 % 2 = 0) (hc : ¬ Nat.Prime (2 * 511 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 511 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 511 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_512 (he : 512 % 2 = 0) (hc : ¬ Nat.Prime (2 * 512 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 512 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 512 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : 513 % 2 = 0) (hc : ¬ Nat.Prime (2 * 513 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 513 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 513 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_514 (he : 514 % 2 = 0) (hc : ¬ Nat.Prime (2 * 514 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 514 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 514 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : 515 % 2 = 0) (hc : ¬ Nat.Prime (2 * 515 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 515 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 515 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_516 (he : 516 % 2 = 0) (hc : ¬ Nat.Prime (2 * 516 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 516 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 516 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_517 (he : 517 % 2 = 0) (hc : ¬ Nat.Prime (2 * 517 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 517 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 517 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_518 (he : 518 % 2 = 0) (hc : ¬ Nat.Prime (2 * 518 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 518 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 518 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : 519 % 2 = 0) (hc : ¬ Nat.Prime (2 * 519 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 519 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 519 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_520 (he : 520 % 2 = 0) (hc : ¬ Nat.Prime (2 * 520 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 520 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 520 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : 521 % 2 = 0) (hc : ¬ Nat.Prime (2 * 521 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 521 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 521 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_522 (he : 522 % 2 = 0) (hc : ¬ Nat.Prime (2 * 522 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 522 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 522 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : 523 % 2 = 0) (hc : ¬ Nat.Prime (2 * 523 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 523 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 523 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_524 (he : 524 % 2 = 0) (hc : ¬ Nat.Prime (2 * 524 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 524 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 524 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_525 (he : 525 % 2 = 0) (hc : ¬ Nat.Prime (2 * 525 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 525 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 525 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_526 (he : 526 % 2 = 0) (hc : ¬ Nat.Prime (2 * 526 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 526 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 526 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : 527 % 2 = 0) (hc : ¬ Nat.Prime (2 * 527 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 527 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 527 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_528 (he : 528 % 2 = 0) (hc : ¬ Nat.Prime (2 * 528 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 528 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 528 + k ^ 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : 529 % 2 = 0) (hc : ¬ Nat.Prime (2 * 529 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 529 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 529 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_530 (he : 530 % 2 = 0) (hc : ¬ Nat.Prime (2 * 530 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 530 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 530 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_531 (he : 531 % 2 = 0) (hc : ¬ Nat.Prime (2 * 531 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 531 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 531 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_532 (he : 532 % 2 = 0) (hc : ¬ Nat.Prime (2 * 532 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 532 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 532 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : 533 % 2 = 0) (hc : ¬ Nat.Prime (2 * 533 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 533 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 533 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_534 (he : 534 % 2 = 0) (hc : ¬ Nat.Prime (2 * 534 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 534 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 534 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_535 (he : 535 % 2 = 0) (hc : ¬ Nat.Prime (2 * 535 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 535 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 535 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_536 (he : 536 % 2 = 0) (hc : ¬ Nat.Prime (2 * 536 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 536 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 536 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : 537 % 2 = 0) (hc : ¬ Nat.Prime (2 * 537 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 537 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 537 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_538 (he : 538 % 2 = 0) (hc : ¬ Nat.Prime (2 * 538 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 538 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 538 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : 539 % 2 = 0) (hc : ¬ Nat.Prime (2 * 539 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 539 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 539 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_540 (he : 540 % 2 = 0) (hc : ¬ Nat.Prime (2 * 540 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 540 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 540 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : 541 % 2 = 0) (hc : ¬ Nat.Prime (2 * 541 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 541 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 541 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_542 (he : 542 % 2 = 0) (hc : ¬ Nat.Prime (2 * 542 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 542 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 542 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : 543 % 2 = 0) (hc : ¬ Nat.Prime (2 * 543 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 543 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 543 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_544 (he : 544 % 2 = 0) (hc : ¬ Nat.Prime (2 * 544 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 544 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 544 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : 545 % 2 = 0) (hc : ¬ Nat.Prime (2 * 545 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 545 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 545 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_546 (he : 546 % 2 = 0) (hc : ¬ Nat.Prime (2 * 546 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 546 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 546 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_547 (he : 547 % 2 = 0) (hc : ¬ Nat.Prime (2 * 547 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 547 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 547 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_548 (he : 548 % 2 = 0) (hc : ¬ Nat.Prime (2 * 548 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 548 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 548 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_549 (he : 549 % 2 = 0) (hc : ¬ Nat.Prime (2 * 549 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 549 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 549 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_550 (he : 550 % 2 = 0) (hc : ¬ Nat.Prime (2 * 550 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 550 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 550 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : 551 % 2 = 0) (hc : ¬ Nat.Prime (2 * 551 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 551 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 551 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_552 (he : 552 % 2 = 0) (hc : ¬ Nat.Prime (2 * 552 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 552 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 552 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : 553 % 2 = 0) (hc : ¬ Nat.Prime (2 * 553 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 553 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 553 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_554 (he : 554 % 2 = 0) (hc : ¬ Nat.Prime (2 * 554 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 554 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 554 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_555 (he : 555 % 2 = 0) (hc : ¬ Nat.Prime (2 * 555 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 555 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 555 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_556 (he : 556 % 2 = 0) (hc : ¬ Nat.Prime (2 * 556 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 556 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 556 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : 557 % 2 = 0) (hc : ¬ Nat.Prime (2 * 557 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 557 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 557 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_558 (he : 558 % 2 = 0) (hc : ¬ Nat.Prime (2 * 558 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 558 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 558 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_559 (he : 559 % 2 = 0) (hc : ¬ Nat.Prime (2 * 559 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 559 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 559 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_560 (he : 560 % 2 = 0) (hc : ¬ Nat.Prime (2 * 560 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 560 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 560 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : 561 % 2 = 0) (hc : ¬ Nat.Prime (2 * 561 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 561 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 561 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_562 (he : 562 % 2 = 0) (hc : ¬ Nat.Prime (2 * 562 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 562 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 562 + k ^ 2) :=
  ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : 563 % 2 = 0) (hc : ¬ Nat.Prime (2 * 563 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 563 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 563 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_564 (he : 564 % 2 = 0) (hc : ¬ Nat.Prime (2 * 564 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 564 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 564 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_565 (he : 565 % 2 = 0) (hc : ¬ Nat.Prime (2 * 565 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 565 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 565 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_566 (he : 566 % 2 = 0) (hc : ¬ Nat.Prime (2 * 566 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 566 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 566 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : 567 % 2 = 0) (hc : ¬ Nat.Prime (2 * 567 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 567 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 567 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_568 (he : 568 % 2 = 0) (hc : ¬ Nat.Prime (2 * 568 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 568 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 568 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : 569 % 2 = 0) (hc : ¬ Nat.Prime (2 * 569 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 569 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 569 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_570 (he : 570 % 2 = 0) (hc : ¬ Nat.Prime (2 * 570 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 570 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 570 + k ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : 571 % 2 = 0) (hc : ¬ Nat.Prime (2 * 571 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 571 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 571 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_572 (he : 572 % 2 = 0) (hc : ¬ Nat.Prime (2 * 572 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 572 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 572 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : 573 % 2 = 0) (hc : ¬ Nat.Prime (2 * 573 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 573 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 573 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_574 (he : 574 % 2 = 0) (hc : ¬ Nat.Prime (2 * 574 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 574 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 574 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : 575 % 2 = 0) (hc : ¬ Nat.Prime (2 * 575 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 575 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 575 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_576 (he : 576 % 2 = 0) (hc : ¬ Nat.Prime (2 * 576 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 576 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 576 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_577 (he : 577 % 2 = 0) (hc : ¬ Nat.Prime (2 * 577 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 577 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 577 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_578 (he : 578 % 2 = 0) (hc : ¬ Nat.Prime (2 * 578 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 578 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 578 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : 579 % 2 = 0) (hc : ¬ Nat.Prime (2 * 579 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 579 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 579 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_580 (he : 580 % 2 = 0) (hc : ¬ Nat.Prime (2 * 580 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 580 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 580 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : 581 % 2 = 0) (hc : ¬ Nat.Prime (2 * 581 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 581 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 581 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_582 (he : 582 % 2 = 0) (hc : ¬ Nat.Prime (2 * 582 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 582 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 582 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : 583 % 2 = 0) (hc : ¬ Nat.Prime (2 * 583 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 583 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 583 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_584 (he : 584 % 2 = 0) (hc : ¬ Nat.Prime (2 * 584 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 584 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 584 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : 585 % 2 = 0) (hc : ¬ Nat.Prime (2 * 585 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 585 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 585 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_586 (he : 586 % 2 = 0) (hc : ¬ Nat.Prime (2 * 586 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 586 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 586 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : 587 % 2 = 0) (hc : ¬ Nat.Prime (2 * 587 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 587 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 587 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_588 (he : 588 % 2 = 0) (hc : ¬ Nat.Prime (2 * 588 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 588 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 588 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : 589 % 2 = 0) (hc : ¬ Nat.Prime (2 * 589 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 589 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 589 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_590 (he : 590 % 2 = 0) (hc : ¬ Nat.Prime (2 * 590 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 590 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 590 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_591 (he : 591 % 2 = 0) (hc : ¬ Nat.Prime (2 * 591 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 591 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 591 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_592 (he : 592 % 2 = 0) (hc : ¬ Nat.Prime (2 * 592 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 592 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 592 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : 593 % 2 = 0) (hc : ¬ Nat.Prime (2 * 593 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 593 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 593 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_594 (he : 594 % 2 = 0) (hc : ¬ Nat.Prime (2 * 594 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 594 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 594 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : 595 % 2 = 0) (hc : ¬ Nat.Prime (2 * 595 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 595 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 595 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_596 (he : 596 % 2 = 0) (hc : ¬ Nat.Prime (2 * 596 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 596 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 596 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_597 (he : 597 % 2 = 0) (hc : ¬ Nat.Prime (2 * 597 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 597 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 597 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_598 (he : 598 % 2 = 0) (hc : ¬ Nat.Prime (2 * 598 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 598 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 598 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : 599 % 2 = 0) (hc : ¬ Nat.Prime (2 * 599 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 599 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 599 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_600 (he : 600 % 2 = 0) (hc : ¬ Nat.Prime (2 * 600 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 600 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 600 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_601 (he : 601 % 2 = 0) (hc : ¬ Nat.Prime (2 * 601 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 601 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 601 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_602 (he : 602 % 2 = 0) (hc : ¬ Nat.Prime (2 * 602 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 602 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 602 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : 603 % 2 = 0) (hc : ¬ Nat.Prime (2 * 603 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 603 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 603 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_604 (he : 604 % 2 = 0) (hc : ¬ Nat.Prime (2 * 604 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 604 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 604 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : 605 % 2 = 0) (hc : ¬ Nat.Prime (2 * 605 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 605 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 605 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_606 (he : 606 % 2 = 0) (hc : ¬ Nat.Prime (2 * 606 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 606 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 606 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_607 (he : 607 % 2 = 0) (hc : ¬ Nat.Prime (2 * 607 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 607 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 607 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_608 (he : 608 % 2 = 0) (hc : ¬ Nat.Prime (2 * 608 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 608 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 608 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_609 (he : 609 % 2 = 0) (hc : ¬ Nat.Prime (2 * 609 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 609 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 609 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_610 (he : 610 % 2 = 0) (hc : ¬ Nat.Prime (2 * 610 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 610 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 610 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : 611 % 2 = 0) (hc : ¬ Nat.Prime (2 * 611 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 611 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 611 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_612 (he : 612 % 2 = 0) (hc : ¬ Nat.Prime (2 * 612 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 612 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 612 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : 613 % 2 = 0) (hc : ¬ Nat.Prime (2 * 613 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 613 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 613 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_614 (he : 614 % 2 = 0) (hc : ¬ Nat.Prime (2 * 614 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 614 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 614 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_615 (he : 615 % 2 = 0) (hc : ¬ Nat.Prime (2 * 615 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 615 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 615 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_616 (he : 616 % 2 = 0) (hc : ¬ Nat.Prime (2 * 616 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 616 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 616 + k ^ 2) :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : 617 % 2 = 0) (hc : ¬ Nat.Prime (2 * 617 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 617 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 617 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_618 (he : 618 % 2 = 0) (hc : ¬ Nat.Prime (2 * 618 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 618 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 618 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_619 (he : 619 % 2 = 0) (hc : ¬ Nat.Prime (2 * 619 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 619 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 619 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_620 (he : 620 % 2 = 0) (hc : ¬ Nat.Prime (2 * 620 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 620 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 620 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : 621 % 2 = 0) (hc : ¬ Nat.Prime (2 * 621 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 621 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 621 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_622 (he : 622 % 2 = 0) (hc : ¬ Nat.Prime (2 * 622 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 622 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 622 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : 623 % 2 = 0) (hc : ¬ Nat.Prime (2 * 623 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 623 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 623 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_624 (he : 624 % 2 = 0) (hc : ¬ Nat.Prime (2 * 624 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 624 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 624 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_625 (he : 625 % 2 = 0) (hc : ¬ Nat.Prime (2 * 625 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 625 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 625 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_626 (he : 626 % 2 = 0) (hc : ¬ Nat.Prime (2 * 626 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 626 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 626 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : 627 % 2 = 0) (hc : ¬ Nat.Prime (2 * 627 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 627 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 627 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_628 (he : 628 % 2 = 0) (hc : ¬ Nat.Prime (2 * 628 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 628 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 628 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : 629 % 2 = 0) (hc : ¬ Nat.Prime (2 * 629 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 629 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 629 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_630 (he : 630 % 2 = 0) (hc : ¬ Nat.Prime (2 * 630 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 630 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 630 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : 631 % 2 = 0) (hc : ¬ Nat.Prime (2 * 631 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 631 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 631 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_632 (he : 632 % 2 = 0) (hc : ¬ Nat.Prime (2 * 632 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 632 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 632 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : 633 % 2 = 0) (hc : ¬ Nat.Prime (2 * 633 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 633 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 633 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_634 (he : 634 % 2 = 0) (hc : ¬ Nat.Prime (2 * 634 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 634 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 634 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : 635 % 2 = 0) (hc : ¬ Nat.Prime (2 * 635 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 635 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 635 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_636 (he : 636 % 2 = 0) (hc : ¬ Nat.Prime (2 * 636 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 636 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 636 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : 637 % 2 = 0) (hc : ¬ Nat.Prime (2 * 637 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 637 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 637 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_638 (he : 638 % 2 = 0) (hc : ¬ Nat.Prime (2 * 638 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 638 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 638 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_639 (he : 639 % 2 = 0) (hc : ¬ Nat.Prime (2 * 639 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 639 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 639 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_640 (he : 640 % 2 = 0) (hc : ¬ Nat.Prime (2 * 640 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 640 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 640 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : 641 % 2 = 0) (hc : ¬ Nat.Prime (2 * 641 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 641 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 641 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_642 (he : 642 % 2 = 0) (hc : ¬ Nat.Prime (2 * 642 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 642 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 642 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : 643 % 2 = 0) (hc : ¬ Nat.Prime (2 * 643 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 643 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 643 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_644 (he : 644 % 2 = 0) (hc : ¬ Nat.Prime (2 * 644 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 644 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 644 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_645 (he : 645 % 2 = 0) (hc : ¬ Nat.Prime (2 * 645 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 645 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 645 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_646 (he : 646 % 2 = 0) (hc : ¬ Nat.Prime (2 * 646 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 646 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 646 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : 647 % 2 = 0) (hc : ¬ Nat.Prime (2 * 647 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 647 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 647 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_648 (he : 648 % 2 = 0) (hc : ¬ Nat.Prime (2 * 648 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 648 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 648 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_649 (he : 649 % 2 = 0) (hc : ¬ Nat.Prime (2 * 649 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 649 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 649 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_650 (he : 650 % 2 = 0) (hc : ¬ Nat.Prime (2 * 650 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 650 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 650 + k ^ 2) :=
  absurd (by norm_num) hc

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0 h1
  exact block_626_650 n h626 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop := ∀ n : ℕ, 650 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
