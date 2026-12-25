import OMAReductions.R_oeis_a232109_R1_H2_R1_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232109.R1.H2.R1.H3.R1 at m = 632 (cases in [483, 632]). -/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1

private theorem exists_483 (h1 : ¬ (3 * 483 + 2).Prime) (h2 : ¬ (3 * 483 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 483 ∧ (6 * k + 7).Prime ∧ (3 * 483 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_484 (h1 : ¬ (3 * 484 + 2).Prime) (h2 : ¬ (3 * 484 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 484 ∧ (6 * k + 7).Prime ∧ (3 * 484 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (h1 : ¬ (3 * 485 + 2).Prime) (h2 : ¬ (3 * 485 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 485 ∧ (6 * k + 7).Prime ∧ (3 * 485 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (h1 : ¬ (3 * 486 + 2).Prime) (h2 : ¬ (3 * 486 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 486 ∧ (6 * k + 7).Prime ∧ (3 * 486 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (h1 : ¬ (3 * 487 + 2).Prime) (h2 : ¬ (3 * 487 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 487 ∧ (6 * k + 7).Prime ∧ (3 * 487 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (h1 : ¬ (3 * 488 + 2).Prime) (h2 : ¬ (3 * 488 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 488 ∧ (6 * k + 7).Prime ∧ (3 * 488 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (h1 : ¬ (3 * 489 + 2).Prime) (h2 : ¬ (3 * 489 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 489 ∧ (6 * k + 7).Prime ∧ (3 * 489 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (h1 : ¬ (3 * 490 + 2).Prime) (h2 : ¬ (3 * 490 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 490 ∧ (6 * k + 7).Prime ∧ (3 * 490 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (h1 : ¬ (3 * 491 + 2).Prime) (h2 : ¬ (3 * 491 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 491 ∧ (6 * k + 7).Prime ∧ (3 * 491 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (h1 : ¬ (3 * 492 + 2).Prime) (h2 : ¬ (3 * 492 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 492 ∧ (6 * k + 7).Prime ∧ (3 * 492 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_493 (h1 : ¬ (3 * 493 + 2).Prime) (h2 : ¬ (3 * 493 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 493 ∧ (6 * k + 7).Prime ∧ (3 * 493 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_494 (h1 : ¬ (3 * 494 + 2).Prime) (h2 : ¬ (3 * 494 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 494 ∧ (6 * k + 7).Prime ∧ (3 * 494 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_495 (h1 : ¬ (3 * 495 + 2).Prime) (h2 : ¬ (3 * 495 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 495 ∧ (6 * k + 7).Prime ∧ (3 * 495 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_496 (h1 : ¬ (3 * 496 + 2).Prime) (h2 : ¬ (3 * 496 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 496 ∧ (6 * k + 7).Prime ∧ (3 * 496 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_497 (h1 : ¬ (3 * 497 + 2).Prime) (h2 : ¬ (3 * 497 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 497 ∧ (6 * k + 7).Prime ∧ (3 * 497 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_498 (h1 : ¬ (3 * 498 + 2).Prime) (h2 : ¬ (3 * 498 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 498 ∧ (6 * k + 7).Prime ∧ (3 * 498 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_499 (h1 : ¬ (3 * 499 + 2).Prime) (h2 : ¬ (3 * 499 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 499 ∧ (6 * k + 7).Prime ∧ (3 * 499 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_500 (h1 : ¬ (3 * 500 + 2).Prime) (h2 : ¬ (3 * 500 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 500 ∧ (6 * k + 7).Prime ∧ (3 * 500 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (h1 : ¬ (3 * 501 + 2).Prime) (h2 : ¬ (3 * 501 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 501 ∧ (6 * k + 7).Prime ∧ (3 * 501 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (h1 : ¬ (3 * 502 + 2).Prime) (h2 : ¬ (3 * 502 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 502 ∧ (6 * k + 7).Prime ∧ (3 * 502 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_503 (h1 : ¬ (3 * 503 + 2).Prime) (h2 : ¬ (3 * 503 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 503 ∧ (6 * k + 7).Prime ∧ (3 * 503 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_504 (h1 : ¬ (3 * 504 + 2).Prime) (h2 : ¬ (3 * 504 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 504 ∧ (6 * k + 7).Prime ∧ (3 * 504 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (h1 : ¬ (3 * 505 + 2).Prime) (h2 : ¬ (3 * 505 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 505 ∧ (6 * k + 7).Prime ∧ (3 * 505 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (h1 : ¬ (3 * 506 + 2).Prime) (h2 : ¬ (3 * 506 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 506 ∧ (6 * k + 7).Prime ∧ (3 * 506 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_507 (h1 : ¬ (3 * 507 + 2).Prime) (h2 : ¬ (3 * 507 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 507 ∧ (6 * k + 7).Prime ∧ (3 * 507 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_508 (h1 : ¬ (3 * 508 + 2).Prime) (h2 : ¬ (3 * 508 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 508 ∧ (6 * k + 7).Prime ∧ (3 * 508 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (h1 : ¬ (3 * 509 + 2).Prime) (h2 : ¬ (3 * 509 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 509 ∧ (6 * k + 7).Prime ∧ (3 * 509 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (h1 : ¬ (3 * 510 + 2).Prime) (h2 : ¬ (3 * 510 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 510 ∧ (6 * k + 7).Prime ∧ (3 * 510 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (h1 : ¬ (3 * 511 + 2).Prime) (h2 : ¬ (3 * 511 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 511 ∧ (6 * k + 7).Prime ∧ (3 * 511 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (h1 : ¬ (3 * 512 + 2).Prime) (h2 : ¬ (3 * 512 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 512 ∧ (6 * k + 7).Prime ∧ (3 * 512 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (h1 : ¬ (3 * 513 + 2).Prime) (h2 : ¬ (3 * 513 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 513 ∧ (6 * k + 7).Prime ∧ (3 * 513 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (h1 : ¬ (3 * 514 + 2).Prime) (h2 : ¬ (3 * 514 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 514 ∧ (6 * k + 7).Prime ∧ (3 * 514 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (h1 : ¬ (3 * 515 + 2).Prime) (h2 : ¬ (3 * 515 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 515 ∧ (6 * k + 7).Prime ∧ (3 * 515 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (h1 : ¬ (3 * 516 + 2).Prime) (h2 : ¬ (3 * 516 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 516 ∧ (6 * k + 7).Prime ∧ (3 * 516 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_517 (h1 : ¬ (3 * 517 + 2).Prime) (h2 : ¬ (3 * 517 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 517 ∧ (6 * k + 7).Prime ∧ (3 * 517 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_518 (h1 : ¬ (3 * 518 + 2).Prime) (h2 : ¬ (3 * 518 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 518 ∧ (6 * k + 7).Prime ∧ (3 * 518 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_519 (h1 : ¬ (3 * 519 + 2).Prime) (h2 : ¬ (3 * 519 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 519 ∧ (6 * k + 7).Prime ∧ (3 * 519 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_520 (h1 : ¬ (3 * 520 + 2).Prime) (h2 : ¬ (3 * 520 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 520 ∧ (6 * k + 7).Prime ∧ (3 * 520 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (h1 : ¬ (3 * 521 + 2).Prime) (h2 : ¬ (3 * 521 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 521 ∧ (6 * k + 7).Prime ∧ (3 * 521 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (h1 : ¬ (3 * 522 + 2).Prime) (h2 : ¬ (3 * 522 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 522 ∧ (6 * k + 7).Prime ∧ (3 * 522 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_523 (h1 : ¬ (3 * 523 + 2).Prime) (h2 : ¬ (3 * 523 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 523 ∧ (6 * k + 7).Prime ∧ (3 * 523 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_524 (h1 : ¬ (3 * 524 + 2).Prime) (h2 : ¬ (3 * 524 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 524 ∧ (6 * k + 7).Prime ∧ (3 * 524 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (h1 : ¬ (3 * 525 + 2).Prime) (h2 : ¬ (3 * 525 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 525 ∧ (6 * k + 7).Prime ∧ (3 * 525 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (h1 : ¬ (3 * 526 + 2).Prime) (h2 : ¬ (3 * 526 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 526 ∧ (6 * k + 7).Prime ∧ (3 * 526 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_527 (h1 : ¬ (3 * 527 + 2).Prime) (h2 : ¬ (3 * 527 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 527 ∧ (6 * k + 7).Prime ∧ (3 * 527 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_528 (h1 : ¬ (3 * 528 + 2).Prime) (h2 : ¬ (3 * 528 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 528 ∧ (6 * k + 7).Prime ∧ (3 * 528 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (h1 : ¬ (3 * 529 + 2).Prime) (h2 : ¬ (3 * 529 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 529 ∧ (6 * k + 7).Prime ∧ (3 * 529 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (h1 : ¬ (3 * 530 + 2).Prime) (h2 : ¬ (3 * 530 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 530 ∧ (6 * k + 7).Prime ∧ (3 * 530 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (h1 : ¬ (3 * 531 + 2).Prime) (h2 : ¬ (3 * 531 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 531 ∧ (6 * k + 7).Prime ∧ (3 * 531 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (h1 : ¬ (3 * 532 + 2).Prime) (h2 : ¬ (3 * 532 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 532 ∧ (6 * k + 7).Prime ∧ (3 * 532 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_533 (h1 : ¬ (3 * 533 + 2).Prime) (h2 : ¬ (3 * 533 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 533 ∧ (6 * k + 7).Prime ∧ (3 * 533 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_534 (h1 : ¬ (3 * 534 + 2).Prime) (h2 : ¬ (3 * 534 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 534 ∧ (6 * k + 7).Prime ∧ (3 * 534 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_535 (h1 : ¬ (3 * 535 + 2).Prime) (h2 : ¬ (3 * 535 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 535 ∧ (6 * k + 7).Prime ∧ (3 * 535 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_536 (h1 : ¬ (3 * 536 + 2).Prime) (h2 : ¬ (3 * 536 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 536 ∧ (6 * k + 7).Prime ∧ (3 * 536 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_537 (h1 : ¬ (3 * 537 + 2).Prime) (h2 : ¬ (3 * 537 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 537 ∧ (6 * k + 7).Prime ∧ (3 * 537 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_538 (h1 : ¬ (3 * 538 + 2).Prime) (h2 : ¬ (3 * 538 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 538 ∧ (6 * k + 7).Prime ∧ (3 * 538 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_539 (h1 : ¬ (3 * 539 + 2).Prime) (h2 : ¬ (3 * 539 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 539 ∧ (6 * k + 7).Prime ∧ (3 * 539 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_540 (h1 : ¬ (3 * 540 + 2).Prime) (h2 : ¬ (3 * 540 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 540 ∧ (6 * k + 7).Prime ∧ (3 * 540 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (h1 : ¬ (3 * 541 + 2).Prime) (h2 : ¬ (3 * 541 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 541 ∧ (6 * k + 7).Prime ∧ (3 * 541 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (h1 : ¬ (3 * 542 + 2).Prime) (h2 : ¬ (3 * 542 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 542 ∧ (6 * k + 7).Prime ∧ (3 * 542 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (h1 : ¬ (3 * 543 + 2).Prime) (h2 : ¬ (3 * 543 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 543 ∧ (6 * k + 7).Prime ∧ (3 * 543 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (h1 : ¬ (3 * 544 + 2).Prime) (h2 : ¬ (3 * 544 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 544 ∧ (6 * k + 7).Prime ∧ (3 * 544 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_545 (h1 : ¬ (3 * 545 + 2).Prime) (h2 : ¬ (3 * 545 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 545 ∧ (6 * k + 7).Prime ∧ (3 * 545 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_546 (h1 : ¬ (3 * 546 + 2).Prime) (h2 : ¬ (3 * 546 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 546 ∧ (6 * k + 7).Prime ∧ (3 * 546 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (h1 : ¬ (3 * 547 + 2).Prime) (h2 : ¬ (3 * 547 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 547 ∧ (6 * k + 7).Prime ∧ (3 * 547 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (h1 : ¬ (3 * 548 + 2).Prime) (h2 : ¬ (3 * 548 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 548 ∧ (6 * k + 7).Prime ∧ (3 * 548 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (h1 : ¬ (3 * 549 + 2).Prime) (h2 : ¬ (3 * 549 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 549 ∧ (6 * k + 7).Prime ∧ (3 * 549 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (h1 : ¬ (3 * 550 + 2).Prime) (h2 : ¬ (3 * 550 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 550 ∧ (6 * k + 7).Prime ∧ (3 * 550 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (h1 : ¬ (3 * 551 + 2).Prime) (h2 : ¬ (3 * 551 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 551 ∧ (6 * k + 7).Prime ∧ (3 * 551 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (h1 : ¬ (3 * 552 + 2).Prime) (h2 : ¬ (3 * 552 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 552 ∧ (6 * k + 7).Prime ∧ (3 * 552 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (h1 : ¬ (3 * 553 + 2).Prime) (h2 : ¬ (3 * 553 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 553 ∧ (6 * k + 7).Prime ∧ (3 * 553 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (h1 : ¬ (3 * 554 + 2).Prime) (h2 : ¬ (3 * 554 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 554 ∧ (6 * k + 7).Prime ∧ (3 * 554 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_555 (h1 : ¬ (3 * 555 + 2).Prime) (h2 : ¬ (3 * 555 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 555 ∧ (6 * k + 7).Prime ∧ (3 * 555 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_556 (h1 : ¬ (3 * 556 + 2).Prime) (h2 : ¬ (3 * 556 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 556 ∧ (6 * k + 7).Prime ∧ (3 * 556 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (h1 : ¬ (3 * 557 + 2).Prime) (h2 : ¬ (3 * 557 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 557 ∧ (6 * k + 7).Prime ∧ (3 * 557 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (h1 : ¬ (3 * 558 + 2).Prime) (h2 : ¬ (3 * 558 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 558 ∧ (6 * k + 7).Prime ∧ (3 * 558 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (h1 : ¬ (3 * 559 + 2).Prime) (h2 : ¬ (3 * 559 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 559 ∧ (6 * k + 7).Prime ∧ (3 * 559 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (h1 : ¬ (3 * 560 + 2).Prime) (h2 : ¬ (3 * 560 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 560 ∧ (6 * k + 7).Prime ∧ (3 * 560 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (h1 : ¬ (3 * 561 + 2).Prime) (h2 : ¬ (3 * 561 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 561 ∧ (6 * k + 7).Prime ∧ (3 * 561 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (h1 : ¬ (3 * 562 + 2).Prime) (h2 : ¬ (3 * 562 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 562 ∧ (6 * k + 7).Prime ∧ (3 * 562 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (h1 : ¬ (3 * 563 + 2).Prime) (h2 : ¬ (3 * 563 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 563 ∧ (6 * k + 7).Prime ∧ (3 * 563 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (h1 : ¬ (3 * 564 + 2).Prime) (h2 : ¬ (3 * 564 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 564 ∧ (6 * k + 7).Prime ∧ (3 * 564 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_565 (h1 : ¬ (3 * 565 + 2).Prime) (h2 : ¬ (3 * 565 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 565 ∧ (6 * k + 7).Prime ∧ (3 * 565 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_566 (h1 : ¬ (3 * 566 + 2).Prime) (h2 : ¬ (3 * 566 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 566 ∧ (6 * k + 7).Prime ∧ (3 * 566 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (h1 : ¬ (3 * 567 + 2).Prime) (h2 : ¬ (3 * 567 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 567 ∧ (6 * k + 7).Prime ∧ (3 * 567 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (h1 : ¬ (3 * 568 + 2).Prime) (h2 : ¬ (3 * 568 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 568 ∧ (6 * k + 7).Prime ∧ (3 * 568 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_569 (h1 : ¬ (3 * 569 + 2).Prime) (h2 : ¬ (3 * 569 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 569 ∧ (6 * k + 7).Prime ∧ (3 * 569 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_570 (h1 : ¬ (3 * 570 + 2).Prime) (h2 : ¬ (3 * 570 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 570 ∧ (6 * k + 7).Prime ∧ (3 * 570 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (h1 : ¬ (3 * 571 + 2).Prime) (h2 : ¬ (3 * 571 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 571 ∧ (6 * k + 7).Prime ∧ (3 * 571 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (h1 : ¬ (3 * 572 + 2).Prime) (h2 : ¬ (3 * 572 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 572 ∧ (6 * k + 7).Prime ∧ (3 * 572 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_573 (h1 : ¬ (3 * 573 + 2).Prime) (h2 : ¬ (3 * 573 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 573 ∧ (6 * k + 7).Prime ∧ (3 * 573 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_574 (h1 : ¬ (3 * 574 + 2).Prime) (h2 : ¬ (3 * 574 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 574 ∧ (6 * k + 7).Prime ∧ (3 * 574 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (h1 : ¬ (3 * 575 + 2).Prime) (h2 : ¬ (3 * 575 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 575 ∧ (6 * k + 7).Prime ∧ (3 * 575 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (h1 : ¬ (3 * 576 + 2).Prime) (h2 : ¬ (3 * 576 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 576 ∧ (6 * k + 7).Prime ∧ (3 * 576 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_577 (h1 : ¬ (3 * 577 + 2).Prime) (h2 : ¬ (3 * 577 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 577 ∧ (6 * k + 7).Prime ∧ (3 * 577 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_578 (h1 : ¬ (3 * 578 + 2).Prime) (h2 : ¬ (3 * 578 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 578 ∧ (6 * k + 7).Prime ∧ (3 * 578 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (h1 : ¬ (3 * 579 + 2).Prime) (h2 : ¬ (3 * 579 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 579 ∧ (6 * k + 7).Prime ∧ (3 * 579 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (h1 : ¬ (3 * 580 + 2).Prime) (h2 : ¬ (3 * 580 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 580 ∧ (6 * k + 7).Prime ∧ (3 * 580 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (h1 : ¬ (3 * 581 + 2).Prime) (h2 : ¬ (3 * 581 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 581 ∧ (6 * k + 7).Prime ∧ (3 * 581 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (h1 : ¬ (3 * 582 + 2).Prime) (h2 : ¬ (3 * 582 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 582 ∧ (6 * k + 7).Prime ∧ (3 * 582 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (h1 : ¬ (3 * 583 + 2).Prime) (h2 : ¬ (3 * 583 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 583 ∧ (6 * k + 7).Prime ∧ (3 * 583 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (h1 : ¬ (3 * 584 + 2).Prime) (h2 : ¬ (3 * 584 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 584 ∧ (6 * k + 7).Prime ∧ (3 * 584 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (h1 : ¬ (3 * 585 + 2).Prime) (h2 : ¬ (3 * 585 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 585 ∧ (6 * k + 7).Prime ∧ (3 * 585 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (h1 : ¬ (3 * 586 + 2).Prime) (h2 : ¬ (3 * 586 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 586 ∧ (6 * k + 7).Prime ∧ (3 * 586 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (h1 : ¬ (3 * 587 + 2).Prime) (h2 : ¬ (3 * 587 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 587 ∧ (6 * k + 7).Prime ∧ (3 * 587 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (h1 : ¬ (3 * 588 + 2).Prime) (h2 : ¬ (3 * 588 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 588 ∧ (6 * k + 7).Prime ∧ (3 * 588 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (h1 : ¬ (3 * 589 + 2).Prime) (h2 : ¬ (3 * 589 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 589 ∧ (6 * k + 7).Prime ∧ (3 * 589 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (h1 : ¬ (3 * 590 + 2).Prime) (h2 : ¬ (3 * 590 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 590 ∧ (6 * k + 7).Prime ∧ (3 * 590 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (h1 : ¬ (3 * 591 + 2).Prime) (h2 : ¬ (3 * 591 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 591 ∧ (6 * k + 7).Prime ∧ (3 * 591 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (h1 : ¬ (3 * 592 + 2).Prime) (h2 : ¬ (3 * 592 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 592 ∧ (6 * k + 7).Prime ∧ (3 * 592 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (h1 : ¬ (3 * 593 + 2).Prime) (h2 : ¬ (3 * 593 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 593 ∧ (6 * k + 7).Prime ∧ (3 * 593 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (h1 : ¬ (3 * 594 + 2).Prime) (h2 : ¬ (3 * 594 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 594 ∧ (6 * k + 7).Prime ∧ (3 * 594 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_595 (h1 : ¬ (3 * 595 + 2).Prime) (h2 : ¬ (3 * 595 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 595 ∧ (6 * k + 7).Prime ∧ (3 * 595 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_596 (h1 : ¬ (3 * 596 + 2).Prime) (h2 : ¬ (3 * 596 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 596 ∧ (6 * k + 7).Prime ∧ (3 * 596 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (h1 : ¬ (3 * 597 + 2).Prime) (h2 : ¬ (3 * 597 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 597 ∧ (6 * k + 7).Prime ∧ (3 * 597 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (h1 : ¬ (3 * 598 + 2).Prime) (h2 : ¬ (3 * 598 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 598 ∧ (6 * k + 7).Prime ∧ (3 * 598 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (h1 : ¬ (3 * 599 + 2).Prime) (h2 : ¬ (3 * 599 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 599 ∧ (6 * k + 7).Prime ∧ (3 * 599 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (h1 : ¬ (3 * 600 + 2).Prime) (h2 : ¬ (3 * 600 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 600 ∧ (6 * k + 7).Prime ∧ (3 * 600 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (h1 : ¬ (3 * 601 + 2).Prime) (h2 : ¬ (3 * 601 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 601 ∧ (6 * k + 7).Prime ∧ (3 * 601 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (h1 : ¬ (3 * 602 + 2).Prime) (h2 : ¬ (3 * 602 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 602 ∧ (6 * k + 7).Prime ∧ (3 * 602 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_603 (h1 : ¬ (3 * 603 + 2).Prime) (h2 : ¬ (3 * 603 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 603 ∧ (6 * k + 7).Prime ∧ (3 * 603 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_604 (h1 : ¬ (3 * 604 + 2).Prime) (h2 : ¬ (3 * 604 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 604 ∧ (6 * k + 7).Prime ∧ (3 * 604 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (h1 : ¬ (3 * 605 + 2).Prime) (h2 : ¬ (3 * 605 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 605 ∧ (6 * k + 7).Prime ∧ (3 * 605 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (h1 : ¬ (3 * 606 + 2).Prime) (h2 : ¬ (3 * 606 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 606 ∧ (6 * k + 7).Prime ∧ (3 * 606 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_607 (h1 : ¬ (3 * 607 + 2).Prime) (h2 : ¬ (3 * 607 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 607 ∧ (6 * k + 7).Prime ∧ (3 * 607 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_608 (h1 : ¬ (3 * 608 + 2).Prime) (h2 : ¬ (3 * 608 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 608 ∧ (6 * k + 7).Prime ∧ (3 * 608 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (h1 : ¬ (3 * 609 + 2).Prime) (h2 : ¬ (3 * 609 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 609 ∧ (6 * k + 7).Prime ∧ (3 * 609 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (h1 : ¬ (3 * 610 + 2).Prime) (h2 : ¬ (3 * 610 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 610 ∧ (6 * k + 7).Prime ∧ (3 * 610 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (h1 : ¬ (3 * 611 + 2).Prime) (h2 : ¬ (3 * 611 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 611 ∧ (6 * k + 7).Prime ∧ (3 * 611 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (h1 : ¬ (3 * 612 + 2).Prime) (h2 : ¬ (3 * 612 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 612 ∧ (6 * k + 7).Prime ∧ (3 * 612 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (h1 : ¬ (3 * 613 + 2).Prime) (h2 : ¬ (3 * 613 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 613 ∧ (6 * k + 7).Prime ∧ (3 * 613 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (h1 : ¬ (3 * 614 + 2).Prime) (h2 : ¬ (3 * 614 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 614 ∧ (6 * k + 7).Prime ∧ (3 * 614 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_615 (h1 : ¬ (3 * 615 + 2).Prime) (h2 : ¬ (3 * 615 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 615 ∧ (6 * k + 7).Prime ∧ (3 * 615 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_616 (h1 : ¬ (3 * 616 + 2).Prime) (h2 : ¬ (3 * 616 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 616 ∧ (6 * k + 7).Prime ∧ (3 * 616 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (h1 : ¬ (3 * 617 + 2).Prime) (h2 : ¬ (3 * 617 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 617 ∧ (6 * k + 7).Prime ∧ (3 * 617 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (h1 : ¬ (3 * 618 + 2).Prime) (h2 : ¬ (3 * 618 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 618 ∧ (6 * k + 7).Prime ∧ (3 * 618 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (h1 : ¬ (3 * 619 + 2).Prime) (h2 : ¬ (3 * 619 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 619 ∧ (6 * k + 7).Prime ∧ (3 * 619 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (h1 : ¬ (3 * 620 + 2).Prime) (h2 : ¬ (3 * 620 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 620 ∧ (6 * k + 7).Prime ∧ (3 * 620 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (h1 : ¬ (3 * 621 + 2).Prime) (h2 : ¬ (3 * 621 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 621 ∧ (6 * k + 7).Prime ∧ (3 * 621 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (h1 : ¬ (3 * 622 + 2).Prime) (h2 : ¬ (3 * 622 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 622 ∧ (6 * k + 7).Prime ∧ (3 * 622 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_623 (h1 : ¬ (3 * 623 + 2).Prime) (h2 : ¬ (3 * 623 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 623 ∧ (6 * k + 7).Prime ∧ (3 * 623 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_624 (h1 : ¬ (3 * 624 + 2).Prime) (h2 : ¬ (3 * 624 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 624 ∧ (6 * k + 7).Prime ∧ (3 * 624 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_625 (h1 : ¬ (3 * 625 + 2).Prime) (h2 : ¬ (3 * 625 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 625 ∧ (6 * k + 7).Prime ∧ (3 * 625 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_626 (h1 : ¬ (3 * 626 + 2).Prime) (h2 : ¬ (3 * 626 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 626 ∧ (6 * k + 7).Prime ∧ (3 * 626 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (h1 : ¬ (3 * 627 + 2).Prime) (h2 : ¬ (3 * 627 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 627 ∧ (6 * k + 7).Prime ∧ (3 * 627 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (h1 : ¬ (3 * 628 + 2).Prime) (h2 : ¬ (3 * 628 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 628 ∧ (6 * k + 7).Prime ∧ (3 * 628 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_629 (h1 : ¬ (3 * 629 + 2).Prime) (h2 : ¬ (3 * 629 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 629 ∧ (6 * k + 7).Prime ∧ (3 * 629 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_630 (h1 : ¬ (3 * 630 + 2).Prime) (h2 : ¬ (3 * 630 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 630 ∧ (6 * k + 7).Prime ∧ (3 * 630 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (h1 : ¬ (3 * 631 + 2).Prime) (h2 : ¬ (3 * 631 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 631 ∧ (6 * k + 7).Prime ∧ (3 * 631 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (h1 : ¬ (3 * 632 + 2).Prime) (h2 : ¬ (3 * 632 + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < 632 ∧ (6 * k + 7).Prime ∧ (3 * 632 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2

private theorem block_483_507 (m : ℕ) (hlo : 483 ≤ m) (hhi : m ≤ 507) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
private theorem block_508_532 (m : ℕ) (hlo : 508 ≤ m) (hhi : m ≤ 532) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
private theorem block_533_557 (m : ℕ) (hlo : 533 ≤ m) (hhi : m ≤ 557) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
private theorem block_558_582 (m : ℕ) (hlo : 558 ≤ m) (hhi : m ≤ 582) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
private theorem block_583_607 (m : ℕ) (hlo : 583 ≤ m) (hhi : m ≤ 607) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
private theorem block_608_632 (m : ℕ) (hlo : 608 ≤ m) (hhi : m ≤ 632) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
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
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1

private theorem of_range (m : ℕ) (hlo : 483 ≤ m) (hN : m ≤ 632) (h0 : ¬ (3 * m + 2).Prime) (h1 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 508 with h508 | h508
  · exact block_483_507 m hlo (Nat.lt_succ_iff.mp h508) h0 h1
  rcases Nat.lt_or_ge m 533 with h533 | h533
  · exact block_508_532 m h508 (Nat.lt_succ_iff.mp h533) h0 h1
  rcases Nat.lt_or_ge m 558 with h558 | h558
  · exact block_533_557 m h533 (Nat.lt_succ_iff.mp h558) h0 h1
  rcases Nat.lt_or_ge m 583 with h583 | h583
  · exact block_558_582 m h558 (Nat.lt_succ_iff.mp h583) h0 h1
  rcases Nat.lt_or_ge m 608 with h608 | h608
  · exact block_583_607 m h583 (Nat.lt_succ_iff.mp h608) h0 h1
  exact block_608_632 m h608 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 482 < m → m ≤ 632 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop := ∀ m : ℕ, 632 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 483 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 632
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1_H2_R1
