import OMAReductions.R_oeis_a232109_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H1.R1 at m = 633 (cases in [484, 633]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1

private theorem exists_484 (hnp : ¬ (3 * 484 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 484 ∧ (6 * k + 5).Prime ∧ (3 * 484 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_485 (hnp : ¬ (3 * 485 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 485 ∧ (6 * k + 5).Prime ∧ (3 * 485 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hnp : ¬ (3 * 486 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 486 ∧ (6 * k + 5).Prime ∧ (3 * 486 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_487 (hnp : ¬ (3 * 487 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 487 ∧ (6 * k + 5).Prime ∧ (3 * 487 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hnp : ¬ (3 * 488 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 488 ∧ (6 * k + 5).Prime ∧ (3 * 488 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hnp : ¬ (3 * 489 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 489 ∧ (6 * k + 5).Prime ∧ (3 * 489 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hnp : ¬ (3 * 490 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 490 ∧ (6 * k + 5).Prime ∧ (3 * 490 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_491 (hnp : ¬ (3 * 491 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 491 ∧ (6 * k + 5).Prime ∧ (3 * 491 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hnp : ¬ (3 * 492 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 492 ∧ (6 * k + 5).Prime ∧ (3 * 492 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hnp : ¬ (3 * 493 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 493 ∧ (6 * k + 5).Prime ∧ (3 * 493 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hnp : ¬ (3 * 494 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 494 ∧ (6 * k + 5).Prime ∧ (3 * 494 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_495 (hnp : ¬ (3 * 495 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 495 ∧ (6 * k + 5).Prime ∧ (3 * 495 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hnp : ¬ (3 * 496 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 496 ∧ (6 * k + 5).Prime ∧ (3 * 496 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_497 (hnp : ¬ (3 * 497 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 497 ∧ (6 * k + 5).Prime ∧ (3 * 497 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hnp : ¬ (3 * 498 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 498 ∧ (6 * k + 5).Prime ∧ (3 * 498 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hnp : ¬ (3 * 499 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 499 ∧ (6 * k + 5).Prime ∧ (3 * 499 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hnp : ¬ (3 * 500 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 500 ∧ (6 * k + 5).Prime ∧ (3 * 500 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hnp : ¬ (3 * 501 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 501 ∧ (6 * k + 5).Prime ∧ (3 * 501 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hnp : ¬ (3 * 502 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 502 ∧ (6 * k + 5).Prime ∧ (3 * 502 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hnp : ¬ (3 * 503 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 503 ∧ (6 * k + 5).Prime ∧ (3 * 503 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hnp : ¬ (3 * 504 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 504 ∧ (6 * k + 5).Prime ∧ (3 * 504 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hnp : ¬ (3 * 505 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 505 ∧ (6 * k + 5).Prime ∧ (3 * 505 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hnp : ¬ (3 * 506 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 506 ∧ (6 * k + 5).Prime ∧ (3 * 506 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hnp : ¬ (3 * 507 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 507 ∧ (6 * k + 5).Prime ∧ (3 * 507 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hnp : ¬ (3 * 508 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 508 ∧ (6 * k + 5).Prime ∧ (3 * 508 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hnp : ¬ (3 * 509 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 509 ∧ (6 * k + 5).Prime ∧ (3 * 509 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hnp : ¬ (3 * 510 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 510 ∧ (6 * k + 5).Prime ∧ (3 * 510 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_511 (hnp : ¬ (3 * 511 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 511 ∧ (6 * k + 5).Prime ∧ (3 * 511 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hnp : ¬ (3 * 512 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 512 ∧ (6 * k + 5).Prime ∧ (3 * 512 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (hnp : ¬ (3 * 513 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 513 ∧ (6 * k + 5).Prime ∧ (3 * 513 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hnp : ¬ (3 * 514 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 514 ∧ (6 * k + 5).Prime ∧ (3 * 514 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_515 (hnp : ¬ (3 * 515 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 515 ∧ (6 * k + 5).Prime ∧ (3 * 515 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hnp : ¬ (3 * 516 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 516 ∧ (6 * k + 5).Prime ∧ (3 * 516 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_517 (hnp : ¬ (3 * 517 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 517 ∧ (6 * k + 5).Prime ∧ (3 * 517 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hnp : ¬ (3 * 518 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 518 ∧ (6 * k + 5).Prime ∧ (3 * 518 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hnp : ¬ (3 * 519 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 519 ∧ (6 * k + 5).Prime ∧ (3 * 519 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hnp : ¬ (3 * 520 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 520 ∧ (6 * k + 5).Prime ∧ (3 * 520 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hnp : ¬ (3 * 521 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 521 ∧ (6 * k + 5).Prime ∧ (3 * 521 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hnp : ¬ (3 * 522 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 522 ∧ (6 * k + 5).Prime ∧ (3 * 522 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_523 (hnp : ¬ (3 * 523 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 523 ∧ (6 * k + 5).Prime ∧ (3 * 523 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hnp : ¬ (3 * 524 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 524 ∧ (6 * k + 5).Prime ∧ (3 * 524 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hnp : ¬ (3 * 525 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 525 ∧ (6 * k + 5).Prime ∧ (3 * 525 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hnp : ¬ (3 * 526 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 526 ∧ (6 * k + 5).Prime ∧ (3 * 526 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_527 (hnp : ¬ (3 * 527 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 527 ∧ (6 * k + 5).Prime ∧ (3 * 527 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hnp : ¬ (3 * 528 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 528 ∧ (6 * k + 5).Prime ∧ (3 * 528 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (hnp : ¬ (3 * 529 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 529 ∧ (6 * k + 5).Prime ∧ (3 * 529 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hnp : ¬ (3 * 530 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 530 ∧ (6 * k + 5).Prime ∧ (3 * 530 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hnp : ¬ (3 * 531 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 531 ∧ (6 * k + 5).Prime ∧ (3 * 531 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hnp : ¬ (3 * 532 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 532 ∧ (6 * k + 5).Prime ∧ (3 * 532 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_533 (hnp : ¬ (3 * 533 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 533 ∧ (6 * k + 5).Prime ∧ (3 * 533 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hnp : ¬ (3 * 534 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 534 ∧ (6 * k + 5).Prime ∧ (3 * 534 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hnp : ¬ (3 * 535 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 535 ∧ (6 * k + 5).Prime ∧ (3 * 535 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hnp : ¬ (3 * 536 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 536 ∧ (6 * k + 5).Prime ∧ (3 * 536 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_537 (hnp : ¬ (3 * 537 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 537 ∧ (6 * k + 5).Prime ∧ (3 * 537 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hnp : ¬ (3 * 538 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 538 ∧ (6 * k + 5).Prime ∧ (3 * 538 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hnp : ¬ (3 * 539 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 539 ∧ (6 * k + 5).Prime ∧ (3 * 539 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hnp : ¬ (3 * 540 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 540 ∧ (6 * k + 5).Prime ∧ (3 * 540 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_541 (hnp : ¬ (3 * 541 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 541 ∧ (6 * k + 5).Prime ∧ (3 * 541 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hnp : ¬ (3 * 542 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 542 ∧ (6 * k + 5).Prime ∧ (3 * 542 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_543 (hnp : ¬ (3 * 543 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 543 ∧ (6 * k + 5).Prime ∧ (3 * 543 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hnp : ¬ (3 * 544 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 544 ∧ (6 * k + 5).Prime ∧ (3 * 544 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (hnp : ¬ (3 * 545 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 545 ∧ (6 * k + 5).Prime ∧ (3 * 545 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hnp : ¬ (3 * 546 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 546 ∧ (6 * k + 5).Prime ∧ (3 * 546 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hnp : ¬ (3 * 547 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 547 ∧ (6 * k + 5).Prime ∧ (3 * 547 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hnp : ¬ (3 * 548 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 548 ∧ (6 * k + 5).Prime ∧ (3 * 548 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hnp : ¬ (3 * 549 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 549 ∧ (6 * k + 5).Prime ∧ (3 * 549 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hnp : ¬ (3 * 550 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 550 ∧ (6 * k + 5).Prime ∧ (3 * 550 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hnp : ¬ (3 * 551 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 551 ∧ (6 * k + 5).Prime ∧ (3 * 551 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hnp : ¬ (3 * 552 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 552 ∧ (6 * k + 5).Prime ∧ (3 * 552 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_553 (hnp : ¬ (3 * 553 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 553 ∧ (6 * k + 5).Prime ∧ (3 * 553 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hnp : ¬ (3 * 554 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 554 ∧ (6 * k + 5).Prime ∧ (3 * 554 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_555 (hnp : ¬ (3 * 555 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 555 ∧ (6 * k + 5).Prime ∧ (3 * 555 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hnp : ¬ (3 * 556 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 556 ∧ (6 * k + 5).Prime ∧ (3 * 556 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_557 (hnp : ¬ (3 * 557 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 557 ∧ (6 * k + 5).Prime ∧ (3 * 557 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hnp : ¬ (3 * 558 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 558 ∧ (6 * k + 5).Prime ∧ (3 * 558 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hnp : ¬ (3 * 559 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 559 ∧ (6 * k + 5).Prime ∧ (3 * 559 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hnp : ¬ (3 * 560 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 560 ∧ (6 * k + 5).Prime ∧ (3 * 560 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hnp : ¬ (3 * 561 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 561 ∧ (6 * k + 5).Prime ∧ (3 * 561 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hnp : ¬ (3 * 562 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 562 ∧ (6 * k + 5).Prime ∧ (3 * 562 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hnp : ¬ (3 * 563 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 563 ∧ (6 * k + 5).Prime ∧ (3 * 563 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hnp : ¬ (3 * 564 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 564 ∧ (6 * k + 5).Prime ∧ (3 * 564 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_565 (hnp : ¬ (3 * 565 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 565 ∧ (6 * k + 5).Prime ∧ (3 * 565 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hnp : ¬ (3 * 566 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 566 ∧ (6 * k + 5).Prime ∧ (3 * 566 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_567 (hnp : ¬ (3 * 567 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 567 ∧ (6 * k + 5).Prime ∧ (3 * 567 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hnp : ¬ (3 * 568 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 568 ∧ (6 * k + 5).Prime ∧ (3 * 568 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hnp : ¬ (3 * 569 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 569 ∧ (6 * k + 5).Prime ∧ (3 * 569 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hnp : ¬ (3 * 570 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 570 ∧ (6 * k + 5).Prime ∧ (3 * 570 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hnp : ¬ (3 * 571 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 571 ∧ (6 * k + 5).Prime ∧ (3 * 571 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hnp : ¬ (3 * 572 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 572 ∧ (6 * k + 5).Prime ∧ (3 * 572 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hnp : ¬ (3 * 573 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 573 ∧ (6 * k + 5).Prime ∧ (3 * 573 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hnp : ¬ (3 * 574 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 574 ∧ (6 * k + 5).Prime ∧ (3 * 574 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_575 (hnp : ¬ (3 * 575 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 575 ∧ (6 * k + 5).Prime ∧ (3 * 575 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hnp : ¬ (3 * 576 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 576 ∧ (6 * k + 5).Prime ∧ (3 * 576 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (hnp : ¬ (3 * 577 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 577 ∧ (6 * k + 5).Prime ∧ (3 * 577 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hnp : ¬ (3 * 578 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 578 ∧ (6 * k + 5).Prime ∧ (3 * 578 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hnp : ¬ (3 * 579 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 579 ∧ (6 * k + 5).Prime ∧ (3 * 579 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hnp : ¬ (3 * 580 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 580 ∧ (6 * k + 5).Prime ∧ (3 * 580 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_581 (hnp : ¬ (3 * 581 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 581 ∧ (6 * k + 5).Prime ∧ (3 * 581 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hnp : ¬ (3 * 582 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 582 ∧ (6 * k + 5).Prime ∧ (3 * 582 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_583 (hnp : ¬ (3 * 583 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 583 ∧ (6 * k + 5).Prime ∧ (3 * 583 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hnp : ¬ (3 * 584 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 584 ∧ (6 * k + 5).Prime ∧ (3 * 584 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_585 (hnp : ¬ (3 * 585 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 585 ∧ (6 * k + 5).Prime ∧ (3 * 585 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hnp : ¬ (3 * 586 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 586 ∧ (6 * k + 5).Prime ∧ (3 * 586 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_587 (hnp : ¬ (3 * 587 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 587 ∧ (6 * k + 5).Prime ∧ (3 * 587 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hnp : ¬ (3 * 588 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 588 ∧ (6 * k + 5).Prime ∧ (3 * 588 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hnp : ¬ (3 * 589 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 589 ∧ (6 * k + 5).Prime ∧ (3 * 589 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hnp : ¬ (3 * 590 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 590 ∧ (6 * k + 5).Prime ∧ (3 * 590 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hnp : ¬ (3 * 591 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 591 ∧ (6 * k + 5).Prime ∧ (3 * 591 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hnp : ¬ (3 * 592 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 592 ∧ (6 * k + 5).Prime ∧ (3 * 592 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_593 (hnp : ¬ (3 * 593 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 593 ∧ (6 * k + 5).Prime ∧ (3 * 593 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hnp : ¬ (3 * 594 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 594 ∧ (6 * k + 5).Prime ∧ (3 * 594 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_595 (hnp : ¬ (3 * 595 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 595 ∧ (6 * k + 5).Prime ∧ (3 * 595 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hnp : ¬ (3 * 596 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 596 ∧ (6 * k + 5).Prime ∧ (3 * 596 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_597 (hnp : ¬ (3 * 597 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 597 ∧ (6 * k + 5).Prime ∧ (3 * 597 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hnp : ¬ (3 * 598 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 598 ∧ (6 * k + 5).Prime ∧ (3 * 598 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hnp : ¬ (3 * 599 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 599 ∧ (6 * k + 5).Prime ∧ (3 * 599 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hnp : ¬ (3 * 600 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 600 ∧ (6 * k + 5).Prime ∧ (3 * 600 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_601 (hnp : ¬ (3 * 601 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 601 ∧ (6 * k + 5).Prime ∧ (3 * 601 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hnp : ¬ (3 * 602 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 602 ∧ (6 * k + 5).Prime ∧ (3 * 602 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hnp : ¬ (3 * 603 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 603 ∧ (6 * k + 5).Prime ∧ (3 * 603 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hnp : ¬ (3 * 604 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 604 ∧ (6 * k + 5).Prime ∧ (3 * 604 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hnp : ¬ (3 * 605 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 605 ∧ (6 * k + 5).Prime ∧ (3 * 605 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hnp : ¬ (3 * 606 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 606 ∧ (6 * k + 5).Prime ∧ (3 * 606 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hnp : ¬ (3 * 607 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 607 ∧ (6 * k + 5).Prime ∧ (3 * 607 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hnp : ¬ (3 * 608 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 608 ∧ (6 * k + 5).Prime ∧ (3 * 608 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hnp : ¬ (3 * 609 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 609 ∧ (6 * k + 5).Prime ∧ (3 * 609 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hnp : ¬ (3 * 610 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 610 ∧ (6 * k + 5).Prime ∧ (3 * 610 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_611 (hnp : ¬ (3 * 611 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 611 ∧ (6 * k + 5).Prime ∧ (3 * 611 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hnp : ¬ (3 * 612 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 612 ∧ (6 * k + 5).Prime ∧ (3 * 612 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hnp : ¬ (3 * 613 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 613 ∧ (6 * k + 5).Prime ∧ (3 * 613 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hnp : ¬ (3 * 614 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 614 ∧ (6 * k + 5).Prime ∧ (3 * 614 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hnp : ¬ (3 * 615 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 615 ∧ (6 * k + 5).Prime ∧ (3 * 615 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hnp : ¬ (3 * 616 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 616 ∧ (6 * k + 5).Prime ∧ (3 * 616 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hnp : ¬ (3 * 617 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 617 ∧ (6 * k + 5).Prime ∧ (3 * 617 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hnp : ¬ (3 * 618 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 618 ∧ (6 * k + 5).Prime ∧ (3 * 618 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hnp : ¬ (3 * 619 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 619 ∧ (6 * k + 5).Prime ∧ (3 * 619 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hnp : ¬ (3 * 620 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 620 ∧ (6 * k + 5).Prime ∧ (3 * 620 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_621 (hnp : ¬ (3 * 621 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 621 ∧ (6 * k + 5).Prime ∧ (3 * 621 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hnp : ¬ (3 * 622 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 622 ∧ (6 * k + 5).Prime ∧ (3 * 622 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_623 (hnp : ¬ (3 * 623 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 623 ∧ (6 * k + 5).Prime ∧ (3 * 623 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hnp : ¬ (3 * 624 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 624 ∧ (6 * k + 5).Prime ∧ (3 * 624 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_625 (hnp : ¬ (3 * 625 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 625 ∧ (6 * k + 5).Prime ∧ (3 * 625 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hnp : ¬ (3 * 626 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 626 ∧ (6 * k + 5).Prime ∧ (3 * 626 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_627 (hnp : ¬ (3 * 627 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 627 ∧ (6 * k + 5).Prime ∧ (3 * 627 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hnp : ¬ (3 * 628 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 628 ∧ (6 * k + 5).Prime ∧ (3 * 628 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hnp : ¬ (3 * 629 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 629 ∧ (6 * k + 5).Prime ∧ (3 * 629 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hnp : ¬ (3 * 630 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 630 ∧ (6 * k + 5).Prime ∧ (3 * 630 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hnp : ¬ (3 * 631 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 631 ∧ (6 * k + 5).Prime ∧ (3 * 631 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hnp : ¬ (3 * 632 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 632 ∧ (6 * k + 5).Prime ∧ (3 * 632 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hnp : ¬ (3 * 633 + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 633 ∧ (6 * k + 5).Prime ∧ (3 * 633 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_484_508 (m : ℕ) (hlo : 484 ≤ m) (hhi : m ≤ 508) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_509_533 (m : ℕ) (hlo : 509 ≤ m) (hhi : m ≤ 533) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_534_558 (m : ℕ) (hlo : 534 ≤ m) (hhi : m ≤ 558) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_559_583 (m : ℕ) (hlo : 559 ≤ m) (hhi : m ≤ 583) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_584_608 (m : ℕ) (hlo : 584 ≤ m) (hhi : m ≤ 608) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
private theorem block_609_633 (m : ℕ) (hlo : 609 ≤ m) (hhi : m ≤ 633) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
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
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0

private theorem of_range (m : ℕ) (hlo : 484 ≤ m) (hN : m ≤ 633) (h0 : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 509 with h509 | h509
  · exact block_484_508 m hlo (Nat.lt_succ_iff.mp h509) h0
  rcases Nat.lt_or_ge m 534 with h534 | h534
  · exact block_509_533 m h509 (Nat.lt_succ_iff.mp h534) h0
  rcases Nat.lt_or_ge m 559 with h559 | h559
  · exact block_534_558 m h534 (Nat.lt_succ_iff.mp h559) h0
  rcases Nat.lt_or_ge m 584 with h584 | h584
  · exact block_559_583 m h559 (Nat.lt_succ_iff.mp h584) h0
  rcases Nat.lt_or_ge m 609 with h609 | h609
  · exact block_584_608 m h584 (Nat.lt_succ_iff.mp h609) h0
  exact block_609_633 m h609 hN h0

def H1 : Prop := ∀ m : ℕ, 483 < m → m ≤ 633 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop := ∀ m : ℕ, 633 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 484 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 633
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1_H2_R1
