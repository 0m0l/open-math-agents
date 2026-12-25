import OMAReductions.R_oeis_a401145_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401145.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (he : Even 501) (h1 : ¬ Nat.Prime (2 * 501 - 1)) (h2 : ¬ Nat.Prime (3 * 501 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 501 ∧ Nat.Prime (501 + a * (501 - a)) :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) (h1 : ¬ Nat.Prime (2 * 502 - 1)) (h2 : ¬ Nat.Prime (3 * 502 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 502 ∧ Nat.Prime (502 + a * (502 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) (h1 : ¬ Nat.Prime (2 * 503 - 1)) (h2 : ¬ Nat.Prime (3 * 503 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 503 ∧ Nat.Prime (503 + a * (503 - a)) :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) (h1 : ¬ Nat.Prime (2 * 504 - 1)) (h2 : ¬ Nat.Prime (3 * 504 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 504 ∧ Nat.Prime (504 + a * (504 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) (h1 : ¬ Nat.Prime (2 * 505 - 1)) (h2 : ¬ Nat.Prime (3 * 505 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 505 ∧ Nat.Prime (505 + a * (505 - a)) :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) (h1 : ¬ Nat.Prime (2 * 506 - 1)) (h2 : ¬ Nat.Prime (3 * 506 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 506 ∧ Nat.Prime (506 + a * (506 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) (h1 : ¬ Nat.Prime (2 * 507 - 1)) (h2 : ¬ Nat.Prime (3 * 507 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 507 ∧ Nat.Prime (507 + a * (507 - a)) :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) (h1 : ¬ Nat.Prime (2 * 508 - 1)) (h2 : ¬ Nat.Prime (3 * 508 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 508 ∧ Nat.Prime (508 + a * (508 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) (h1 : ¬ Nat.Prime (2 * 509 - 1)) (h2 : ¬ Nat.Prime (3 * 509 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 509 ∧ Nat.Prime (509 + a * (509 - a)) :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) (h1 : ¬ Nat.Prime (2 * 510 - 1)) (h2 : ¬ Nat.Prime (3 * 510 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 510 ∧ Nat.Prime (510 + a * (510 - a)) :=
  absurd (by norm_num) h1
private theorem exists_511 (he : Even 511) (h1 : ¬ Nat.Prime (2 * 511 - 1)) (h2 : ¬ Nat.Prime (3 * 511 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 511 ∧ Nat.Prime (511 + a * (511 - a)) :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) (h1 : ¬ Nat.Prime (2 * 512 - 1)) (h2 : ¬ Nat.Prime (3 * 512 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 512 ∧ Nat.Prime (512 + a * (512 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) (h1 : ¬ Nat.Prime (2 * 513 - 1)) (h2 : ¬ Nat.Prime (3 * 513 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 513 ∧ Nat.Prime (513 + a * (513 - a)) :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) (h1 : ¬ Nat.Prime (2 * 514 - 1)) (h2 : ¬ Nat.Prime (3 * 514 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 514 ∧ Nat.Prime (514 + a * (514 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) (h1 : ¬ Nat.Prime (2 * 515 - 1)) (h2 : ¬ Nat.Prime (3 * 515 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 515 ∧ Nat.Prime (515 + a * (515 - a)) :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) (h1 : ¬ Nat.Prime (2 * 516 - 1)) (h2 : ¬ Nat.Prime (3 * 516 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 516 ∧ Nat.Prime (516 + a * (516 - a)) :=
  absurd (by norm_num) h1
private theorem exists_517 (he : Even 517) (h1 : ¬ Nat.Prime (2 * 517 - 1)) (h2 : ¬ Nat.Prime (3 * 517 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 517 ∧ Nat.Prime (517 + a * (517 - a)) :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) (h1 : ¬ Nat.Prime (2 * 518 - 1)) (h2 : ¬ Nat.Prime (3 * 518 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 518 ∧ Nat.Prime (518 + a * (518 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) (h1 : ¬ Nat.Prime (2 * 519 - 1)) (h2 : ¬ Nat.Prime (3 * 519 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 519 ∧ Nat.Prime (519 + a * (519 - a)) :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) (h1 : ¬ Nat.Prime (2 * 520 - 1)) (h2 : ¬ Nat.Prime (3 * 520 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 520 ∧ Nat.Prime (520 + a * (520 - a)) :=
  absurd (by norm_num) h1
private theorem exists_521 (he : Even 521) (h1 : ¬ Nat.Prime (2 * 521 - 1)) (h2 : ¬ Nat.Prime (3 * 521 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 521 ∧ Nat.Prime (521 + a * (521 - a)) :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) (h1 : ¬ Nat.Prime (2 * 522 - 1)) (h2 : ¬ Nat.Prime (3 * 522 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 522 ∧ Nat.Prime (522 + a * (522 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) (h1 : ¬ Nat.Prime (2 * 523 - 1)) (h2 : ¬ Nat.Prime (3 * 523 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 523 ∧ Nat.Prime (523 + a * (523 - a)) :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) (h1 : ¬ Nat.Prime (2 * 524 - 1)) (h2 : ¬ Nat.Prime (3 * 524 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 524 ∧ Nat.Prime (524 + a * (524 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) (h1 : ¬ Nat.Prime (2 * 525 - 1)) (h2 : ¬ Nat.Prime (3 * 525 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 525 ∧ Nat.Prime (525 + a * (525 - a)) :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) (h1 : ¬ Nat.Prime (2 * 526 - 1)) (h2 : ¬ Nat.Prime (3 * 526 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 526 ∧ Nat.Prime (526 + a * (526 - a)) :=
  absurd (by norm_num) h1
private theorem exists_527 (he : Even 527) (h1 : ¬ Nat.Prime (2 * 527 - 1)) (h2 : ¬ Nat.Prime (3 * 527 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 527 ∧ Nat.Prime (527 + a * (527 - a)) :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) (h1 : ¬ Nat.Prime (2 * 528 - 1)) (h2 : ¬ Nat.Prime (3 * 528 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 528 ∧ Nat.Prime (528 + a * (528 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) (h1 : ¬ Nat.Prime (2 * 529 - 1)) (h2 : ¬ Nat.Prime (3 * 529 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 529 ∧ Nat.Prime (529 + a * (529 - a)) :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) (h1 : ¬ Nat.Prime (2 * 530 - 1)) (h2 : ¬ Nat.Prime (3 * 530 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 530 ∧ Nat.Prime (530 + a * (530 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) (h1 : ¬ Nat.Prime (2 * 531 - 1)) (h2 : ¬ Nat.Prime (3 * 531 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 531 ∧ Nat.Prime (531 + a * (531 - a)) :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) (h1 : ¬ Nat.Prime (2 * 532 - 1)) (h2 : ¬ Nat.Prime (3 * 532 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 532 ∧ Nat.Prime (532 + a * (532 - a)) :=
  absurd (by norm_num) h1
private theorem exists_533 (he : Even 533) (h1 : ¬ Nat.Prime (2 * 533 - 1)) (h2 : ¬ Nat.Prime (3 * 533 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 533 ∧ Nat.Prime (533 + a * (533 - a)) :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) (h1 : ¬ Nat.Prime (2 * 534 - 1)) (h2 : ¬ Nat.Prime (3 * 534 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 534 ∧ Nat.Prime (534 + a * (534 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) (h1 : ¬ Nat.Prime (2 * 535 - 1)) (h2 : ¬ Nat.Prime (3 * 535 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 535 ∧ Nat.Prime (535 + a * (535 - a)) :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) (h1 : ¬ Nat.Prime (2 * 536 - 1)) (h2 : ¬ Nat.Prime (3 * 536 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 536 ∧ Nat.Prime (536 + a * (536 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) (h1 : ¬ Nat.Prime (2 * 537 - 1)) (h2 : ¬ Nat.Prime (3 * 537 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 537 ∧ Nat.Prime (537 + a * (537 - a)) :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) (h1 : ¬ Nat.Prime (2 * 538 - 1)) (h2 : ¬ Nat.Prime (3 * 538 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 538 ∧ Nat.Prime (538 + a * (538 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) (h1 : ¬ Nat.Prime (2 * 539 - 1)) (h2 : ¬ Nat.Prime (3 * 539 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 539 ∧ Nat.Prime (539 + a * (539 - a)) :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) (h1 : ¬ Nat.Prime (2 * 540 - 1)) (h2 : ¬ Nat.Prime (3 * 540 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 540 ∧ Nat.Prime (540 + a * (540 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) (h1 : ¬ Nat.Prime (2 * 541 - 1)) (h2 : ¬ Nat.Prime (3 * 541 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 541 ∧ Nat.Prime (541 + a * (541 - a)) :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) (h1 : ¬ Nat.Prime (2 * 542 - 1)) (h2 : ¬ Nat.Prime (3 * 542 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 542 ∧ Nat.Prime (542 + a * (542 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) (h1 : ¬ Nat.Prime (2 * 543 - 1)) (h2 : ¬ Nat.Prime (3 * 543 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 543 ∧ Nat.Prime (543 + a * (543 - a)) :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) (h1 : ¬ Nat.Prime (2 * 544 - 1)) (h2 : ¬ Nat.Prime (3 * 544 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 544 ∧ Nat.Prime (544 + a * (544 - a)) :=
  absurd (by norm_num) h1
private theorem exists_545 (he : Even 545) (h1 : ¬ Nat.Prime (2 * 545 - 1)) (h2 : ¬ Nat.Prime (3 * 545 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 545 ∧ Nat.Prime (545 + a * (545 - a)) :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) (h1 : ¬ Nat.Prime (2 * 546 - 1)) (h2 : ¬ Nat.Prime (3 * 546 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 546 ∧ Nat.Prime (546 + a * (546 - a)) :=
  absurd (by norm_num) h1
private theorem exists_547 (he : Even 547) (h1 : ¬ Nat.Prime (2 * 547 - 1)) (h2 : ¬ Nat.Prime (3 * 547 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 547 ∧ Nat.Prime (547 + a * (547 - a)) :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) (h1 : ¬ Nat.Prime (2 * 548 - 1)) (h2 : ¬ Nat.Prime (3 * 548 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 548 ∧ Nat.Prime (548 + a * (548 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) (h1 : ¬ Nat.Prime (2 * 549 - 1)) (h2 : ¬ Nat.Prime (3 * 549 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 549 ∧ Nat.Prime (549 + a * (549 - a)) :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) (h1 : ¬ Nat.Prime (2 * 550 - 1)) (h2 : ¬ Nat.Prime (3 * 550 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 550 ∧ Nat.Prime (550 + a * (550 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) (h1 : ¬ Nat.Prime (2 * 551 - 1)) (h2 : ¬ Nat.Prime (3 * 551 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 551 ∧ Nat.Prime (551 + a * (551 - a)) :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) (h1 : ¬ Nat.Prime (2 * 552 - 1)) (h2 : ¬ Nat.Prime (3 * 552 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 552 ∧ Nat.Prime (552 + a * (552 - a)) :=
  absurd (by norm_num) h1
private theorem exists_553 (he : Even 553) (h1 : ¬ Nat.Prime (2 * 553 - 1)) (h2 : ¬ Nat.Prime (3 * 553 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 553 ∧ Nat.Prime (553 + a * (553 - a)) :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) (h1 : ¬ Nat.Prime (2 * 554 - 1)) (h2 : ¬ Nat.Prime (3 * 554 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 554 ∧ Nat.Prime (554 + a * (554 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) (h1 : ¬ Nat.Prime (2 * 555 - 1)) (h2 : ¬ Nat.Prime (3 * 555 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 555 ∧ Nat.Prime (555 + a * (555 - a)) :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) (h1 : ¬ Nat.Prime (2 * 556 - 1)) (h2 : ¬ Nat.Prime (3 * 556 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 556 ∧ Nat.Prime (556 + a * (556 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) (h1 : ¬ Nat.Prime (2 * 557 - 1)) (h2 : ¬ Nat.Prime (3 * 557 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 557 ∧ Nat.Prime (557 + a * (557 - a)) :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) (h1 : ¬ Nat.Prime (2 * 558 - 1)) (h2 : ¬ Nat.Prime (3 * 558 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 558 ∧ Nat.Prime (558 + a * (558 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) (h1 : ¬ Nat.Prime (2 * 559 - 1)) (h2 : ¬ Nat.Prime (3 * 559 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 559 ∧ Nat.Prime (559 + a * (559 - a)) :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) (h1 : ¬ Nat.Prime (2 * 560 - 1)) (h2 : ¬ Nat.Prime (3 * 560 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 560 ∧ Nat.Prime (560 + a * (560 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) (h1 : ¬ Nat.Prime (2 * 561 - 1)) (h2 : ¬ Nat.Prime (3 * 561 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 561 ∧ Nat.Prime (561 + a * (561 - a)) :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) (h1 : ¬ Nat.Prime (2 * 562 - 1)) (h2 : ¬ Nat.Prime (3 * 562 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 562 ∧ Nat.Prime (562 + a * (562 - a)) :=
  absurd (by norm_num) h1
private theorem exists_563 (he : Even 563) (h1 : ¬ Nat.Prime (2 * 563 - 1)) (h2 : ¬ Nat.Prime (3 * 563 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 563 ∧ Nat.Prime (563 + a * (563 - a)) :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) (h1 : ¬ Nat.Prime (2 * 564 - 1)) (h2 : ¬ Nat.Prime (3 * 564 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 564 ∧ Nat.Prime (564 + a * (564 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) (h1 : ¬ Nat.Prime (2 * 565 - 1)) (h2 : ¬ Nat.Prime (3 * 565 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 565 ∧ Nat.Prime (565 + a * (565 - a)) :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) (h1 : ¬ Nat.Prime (2 * 566 - 1)) (h2 : ¬ Nat.Prime (3 * 566 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 566 ∧ Nat.Prime (566 + a * (566 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) (h1 : ¬ Nat.Prime (2 * 567 - 1)) (h2 : ¬ Nat.Prime (3 * 567 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 567 ∧ Nat.Prime (567 + a * (567 - a)) :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) (h1 : ¬ Nat.Prime (2 * 568 - 1)) (h2 : ¬ Nat.Prime (3 * 568 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 568 ∧ Nat.Prime (568 + a * (568 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) (h1 : ¬ Nat.Prime (2 * 569 - 1)) (h2 : ¬ Nat.Prime (3 * 569 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 569 ∧ Nat.Prime (569 + a * (569 - a)) :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) (h1 : ¬ Nat.Prime (2 * 570 - 1)) (h2 : ¬ Nat.Prime (3 * 570 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 570 ∧ Nat.Prime (570 + a * (570 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) (h1 : ¬ Nat.Prime (2 * 571 - 1)) (h2 : ¬ Nat.Prime (3 * 571 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 571 ∧ Nat.Prime (571 + a * (571 - a)) :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) (h1 : ¬ Nat.Prime (2 * 572 - 1)) (h2 : ¬ Nat.Prime (3 * 572 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 572 ∧ Nat.Prime (572 + a * (572 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) (h1 : ¬ Nat.Prime (2 * 573 - 1)) (h2 : ¬ Nat.Prime (3 * 573 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 573 ∧ Nat.Prime (573 + a * (573 - a)) :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) (h1 : ¬ Nat.Prime (2 * 574 - 1)) (h2 : ¬ Nat.Prime (3 * 574 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 574 ∧ Nat.Prime (574 + a * (574 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) (h1 : ¬ Nat.Prime (2 * 575 - 1)) (h2 : ¬ Nat.Prime (3 * 575 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 575 ∧ Nat.Prime (575 + a * (575 - a)) :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) (h1 : ¬ Nat.Prime (2 * 576 - 1)) (h2 : ¬ Nat.Prime (3 * 576 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 576 ∧ Nat.Prime (576 + a * (576 - a)) :=
  absurd (by norm_num) h1
private theorem exists_577 (he : Even 577) (h1 : ¬ Nat.Prime (2 * 577 - 1)) (h2 : ¬ Nat.Prime (3 * 577 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 577 ∧ Nat.Prime (577 + a * (577 - a)) :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) (h1 : ¬ Nat.Prime (2 * 578 - 1)) (h2 : ¬ Nat.Prime (3 * 578 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 578 ∧ Nat.Prime (578 + a * (578 - a)) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) (h1 : ¬ Nat.Prime (2 * 579 - 1)) (h2 : ¬ Nat.Prime (3 * 579 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 579 ∧ Nat.Prime (579 + a * (579 - a)) :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) (h1 : ¬ Nat.Prime (2 * 580 - 1)) (h2 : ¬ Nat.Prime (3 * 580 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 580 ∧ Nat.Prime (580 + a * (580 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) (h1 : ¬ Nat.Prime (2 * 581 - 1)) (h2 : ¬ Nat.Prime (3 * 581 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 581 ∧ Nat.Prime (581 + a * (581 - a)) :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) (h1 : ¬ Nat.Prime (2 * 582 - 1)) (h2 : ¬ Nat.Prime (3 * 582 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 582 ∧ Nat.Prime (582 + a * (582 - a)) :=
  absurd (by norm_num) h1
private theorem exists_583 (he : Even 583) (h1 : ¬ Nat.Prime (2 * 583 - 1)) (h2 : ¬ Nat.Prime (3 * 583 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 583 ∧ Nat.Prime (583 + a * (583 - a)) :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) (h1 : ¬ Nat.Prime (2 * 584 - 1)) (h2 : ¬ Nat.Prime (3 * 584 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 584 ∧ Nat.Prime (584 + a * (584 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) (h1 : ¬ Nat.Prime (2 * 585 - 1)) (h2 : ¬ Nat.Prime (3 * 585 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 585 ∧ Nat.Prime (585 + a * (585 - a)) :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) (h1 : ¬ Nat.Prime (2 * 586 - 1)) (h2 : ¬ Nat.Prime (3 * 586 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 586 ∧ Nat.Prime (586 + a * (586 - a)) :=
  absurd (by norm_num) h1
private theorem exists_587 (he : Even 587) (h1 : ¬ Nat.Prime (2 * 587 - 1)) (h2 : ¬ Nat.Prime (3 * 587 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 587 ∧ Nat.Prime (587 + a * (587 - a)) :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) (h1 : ¬ Nat.Prime (2 * 588 - 1)) (h2 : ¬ Nat.Prime (3 * 588 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 588 ∧ Nat.Prime (588 + a * (588 - a)) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) (h1 : ¬ Nat.Prime (2 * 589 - 1)) (h2 : ¬ Nat.Prime (3 * 589 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 589 ∧ Nat.Prime (589 + a * (589 - a)) :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) (h1 : ¬ Nat.Prime (2 * 590 - 1)) (h2 : ¬ Nat.Prime (3 * 590 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 590 ∧ Nat.Prime (590 + a * (590 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) (h1 : ¬ Nat.Prime (2 * 591 - 1)) (h2 : ¬ Nat.Prime (3 * 591 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 591 ∧ Nat.Prime (591 + a * (591 - a)) :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) (h1 : ¬ Nat.Prime (2 * 592 - 1)) (h2 : ¬ Nat.Prime (3 * 592 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 592 ∧ Nat.Prime (592 + a * (592 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) (h1 : ¬ Nat.Prime (2 * 593 - 1)) (h2 : ¬ Nat.Prime (3 * 593 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 593 ∧ Nat.Prime (593 + a * (593 - a)) :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) (h1 : ¬ Nat.Prime (2 * 594 - 1)) (h2 : ¬ Nat.Prime (3 * 594 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 594 ∧ Nat.Prime (594 + a * (594 - a)) :=
  absurd (by norm_num) h1
private theorem exists_595 (he : Even 595) (h1 : ¬ Nat.Prime (2 * 595 - 1)) (h2 : ¬ Nat.Prime (3 * 595 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 595 ∧ Nat.Prime (595 + a * (595 - a)) :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) (h1 : ¬ Nat.Prime (2 * 596 - 1)) (h2 : ¬ Nat.Prime (3 * 596 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 596 ∧ Nat.Prime (596 + a * (596 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) (h1 : ¬ Nat.Prime (2 * 597 - 1)) (h2 : ¬ Nat.Prime (3 * 597 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 597 ∧ Nat.Prime (597 + a * (597 - a)) :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) (h1 : ¬ Nat.Prime (2 * 598 - 1)) (h2 : ¬ Nat.Prime (3 * 598 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 598 ∧ Nat.Prime (598 + a * (598 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) (h1 : ¬ Nat.Prime (2 * 599 - 1)) (h2 : ¬ Nat.Prime (3 * 599 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 599 ∧ Nat.Prime (599 + a * (599 - a)) :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) (h1 : ¬ Nat.Prime (2 * 600 - 1)) (h2 : ¬ Nat.Prime (3 * 600 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 600 ∧ Nat.Prime (600 + a * (600 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) (h1 : ¬ Nat.Prime (2 * 601 - 1)) (h2 : ¬ Nat.Prime (3 * 601 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 601 ∧ Nat.Prime (601 + a * (601 - a)) :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) (h1 : ¬ Nat.Prime (2 * 602 - 1)) (h2 : ¬ Nat.Prime (3 * 602 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 602 ∧ Nat.Prime (602 + a * (602 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) (h1 : ¬ Nat.Prime (2 * 603 - 1)) (h2 : ¬ Nat.Prime (3 * 603 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 603 ∧ Nat.Prime (603 + a * (603 - a)) :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) (h1 : ¬ Nat.Prime (2 * 604 - 1)) (h2 : ¬ Nat.Prime (3 * 604 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 604 ∧ Nat.Prime (604 + a * (604 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) (h1 : ¬ Nat.Prime (2 * 605 - 1)) (h2 : ¬ Nat.Prime (3 * 605 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 605 ∧ Nat.Prime (605 + a * (605 - a)) :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) (h1 : ¬ Nat.Prime (2 * 606 - 1)) (h2 : ¬ Nat.Prime (3 * 606 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 606 ∧ Nat.Prime (606 + a * (606 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) (h1 : ¬ Nat.Prime (2 * 607 - 1)) (h2 : ¬ Nat.Prime (3 * 607 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 607 ∧ Nat.Prime (607 + a * (607 - a)) :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) (h1 : ¬ Nat.Prime (2 * 608 - 1)) (h2 : ¬ Nat.Prime (3 * 608 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 608 ∧ Nat.Prime (608 + a * (608 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) (h1 : ¬ Nat.Prime (2 * 609 - 1)) (h2 : ¬ Nat.Prime (3 * 609 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 609 ∧ Nat.Prime (609 + a * (609 - a)) :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) (h1 : ¬ Nat.Prime (2 * 610 - 1)) (h2 : ¬ Nat.Prime (3 * 610 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 610 ∧ Nat.Prime (610 + a * (610 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) (h1 : ¬ Nat.Prime (2 * 611 - 1)) (h2 : ¬ Nat.Prime (3 * 611 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 611 ∧ Nat.Prime (611 + a * (611 - a)) :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) (h1 : ¬ Nat.Prime (2 * 612 - 1)) (h2 : ¬ Nat.Prime (3 * 612 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 612 ∧ Nat.Prime (612 + a * (612 - a)) :=
  absurd (by norm_num) h1
private theorem exists_613 (he : Even 613) (h1 : ¬ Nat.Prime (2 * 613 - 1)) (h2 : ¬ Nat.Prime (3 * 613 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 613 ∧ Nat.Prime (613 + a * (613 - a)) :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) (h1 : ¬ Nat.Prime (2 * 614 - 1)) (h2 : ¬ Nat.Prime (3 * 614 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 614 ∧ Nat.Prime (614 + a * (614 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) (h1 : ¬ Nat.Prime (2 * 615 - 1)) (h2 : ¬ Nat.Prime (3 * 615 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 615 ∧ Nat.Prime (615 + a * (615 - a)) :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) (h1 : ¬ Nat.Prime (2 * 616 - 1)) (h2 : ¬ Nat.Prime (3 * 616 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 616 ∧ Nat.Prime (616 + a * (616 - a)) :=
  absurd (by norm_num) h1
private theorem exists_617 (he : Even 617) (h1 : ¬ Nat.Prime (2 * 617 - 1)) (h2 : ¬ Nat.Prime (3 * 617 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 617 ∧ Nat.Prime (617 + a * (617 - a)) :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) (h1 : ¬ Nat.Prime (2 * 618 - 1)) (h2 : ¬ Nat.Prime (3 * 618 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 618 ∧ Nat.Prime (618 + a * (618 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) (h1 : ¬ Nat.Prime (2 * 619 - 1)) (h2 : ¬ Nat.Prime (3 * 619 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 619 ∧ Nat.Prime (619 + a * (619 - a)) :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) (h1 : ¬ Nat.Prime (2 * 620 - 1)) (h2 : ¬ Nat.Prime (3 * 620 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 620 ∧ Nat.Prime (620 + a * (620 - a)) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) (h1 : ¬ Nat.Prime (2 * 621 - 1)) (h2 : ¬ Nat.Prime (3 * 621 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 621 ∧ Nat.Prime (621 + a * (621 - a)) :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) (h1 : ¬ Nat.Prime (2 * 622 - 1)) (h2 : ¬ Nat.Prime (3 * 622 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 622 ∧ Nat.Prime (622 + a * (622 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) (h1 : ¬ Nat.Prime (2 * 623 - 1)) (h2 : ¬ Nat.Prime (3 * 623 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 623 ∧ Nat.Prime (623 + a * (623 - a)) :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) (h1 : ¬ Nat.Prime (2 * 624 - 1)) (h2 : ¬ Nat.Prime (3 * 624 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 624 ∧ Nat.Prime (624 + a * (624 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) (h1 : ¬ Nat.Prime (2 * 625 - 1)) (h2 : ¬ Nat.Prime (3 * 625 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 625 ∧ Nat.Prime (625 + a * (625 - a)) :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) (h1 : ¬ Nat.Prime (2 * 626 - 1)) (h2 : ¬ Nat.Prime (3 * 626 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 626 ∧ Nat.Prime (626 + a * (626 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) (h1 : ¬ Nat.Prime (2 * 627 - 1)) (h2 : ¬ Nat.Prime (3 * 627 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 627 ∧ Nat.Prime (627 + a * (627 - a)) :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) (h1 : ¬ Nat.Prime (2 * 628 - 1)) (h2 : ¬ Nat.Prime (3 * 628 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 628 ∧ Nat.Prime (628 + a * (628 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) (h1 : ¬ Nat.Prime (2 * 629 - 1)) (h2 : ¬ Nat.Prime (3 * 629 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 629 ∧ Nat.Prime (629 + a * (629 - a)) :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) (h1 : ¬ Nat.Prime (2 * 630 - 1)) (h2 : ¬ Nat.Prime (3 * 630 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 630 ∧ Nat.Prime (630 + a * (630 - a)) :=
  absurd (by norm_num) h1
private theorem exists_631 (he : Even 631) (h1 : ¬ Nat.Prime (2 * 631 - 1)) (h2 : ¬ Nat.Prime (3 * 631 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 631 ∧ Nat.Prime (631 + a * (631 - a)) :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) (h1 : ¬ Nat.Prime (2 * 632 - 1)) (h2 : ¬ Nat.Prime (3 * 632 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 632 ∧ Nat.Prime (632 + a * (632 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) (h1 : ¬ Nat.Prime (2 * 633 - 1)) (h2 : ¬ Nat.Prime (3 * 633 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 633 ∧ Nat.Prime (633 + a * (633 - a)) :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) (h1 : ¬ Nat.Prime (2 * 634 - 1)) (h2 : ¬ Nat.Prime (3 * 634 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 634 ∧ Nat.Prime (634 + a * (634 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) (h1 : ¬ Nat.Prime (2 * 635 - 1)) (h2 : ¬ Nat.Prime (3 * 635 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 635 ∧ Nat.Prime (635 + a * (635 - a)) :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) (h1 : ¬ Nat.Prime (2 * 636 - 1)) (h2 : ¬ Nat.Prime (3 * 636 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 636 ∧ Nat.Prime (636 + a * (636 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) (h1 : ¬ Nat.Prime (2 * 637 - 1)) (h2 : ¬ Nat.Prime (3 * 637 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 637 ∧ Nat.Prime (637 + a * (637 - a)) :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) (h1 : ¬ Nat.Prime (2 * 638 - 1)) (h2 : ¬ Nat.Prime (3 * 638 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 638 ∧ Nat.Prime (638 + a * (638 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) (h1 : ¬ Nat.Prime (2 * 639 - 1)) (h2 : ¬ Nat.Prime (3 * 639 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 639 ∧ Nat.Prime (639 + a * (639 - a)) :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) (h1 : ¬ Nat.Prime (2 * 640 - 1)) (h2 : ¬ Nat.Prime (3 * 640 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 640 ∧ Nat.Prime (640 + a * (640 - a)) :=
  absurd (by norm_num) h1
private theorem exists_641 (he : Even 641) (h1 : ¬ Nat.Prime (2 * 641 - 1)) (h2 : ¬ Nat.Prime (3 * 641 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 641 ∧ Nat.Prime (641 + a * (641 - a)) :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) (h1 : ¬ Nat.Prime (2 * 642 - 1)) (h2 : ¬ Nat.Prime (3 * 642 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 642 ∧ Nat.Prime (642 + a * (642 - a)) :=
  absurd (by norm_num) h1
private theorem exists_643 (he : Even 643) (h1 : ¬ Nat.Prime (2 * 643 - 1)) (h2 : ¬ Nat.Prime (3 * 643 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 643 ∧ Nat.Prime (643 + a * (643 - a)) :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) (h1 : ¬ Nat.Prime (2 * 644 - 1)) (h2 : ¬ Nat.Prime (3 * 644 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 644 ∧ Nat.Prime (644 + a * (644 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) (h1 : ¬ Nat.Prime (2 * 645 - 1)) (h2 : ¬ Nat.Prime (3 * 645 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 645 ∧ Nat.Prime (645 + a * (645 - a)) :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) (h1 : ¬ Nat.Prime (2 * 646 - 1)) (h2 : ¬ Nat.Prime (3 * 646 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 646 ∧ Nat.Prime (646 + a * (646 - a)) :=
  absurd (by norm_num) h1
private theorem exists_647 (he : Even 647) (h1 : ¬ Nat.Prime (2 * 647 - 1)) (h2 : ¬ Nat.Prime (3 * 647 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 647 ∧ Nat.Prime (647 + a * (647 - a)) :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) (h1 : ¬ Nat.Prime (2 * 648 - 1)) (h2 : ¬ Nat.Prime (3 * 648 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 648 ∧ Nat.Prime (648 + a * (648 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) (h1 : ¬ Nat.Prime (2 * 649 - 1)) (h2 : ¬ Nat.Prime (3 * 649 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 649 ∧ Nat.Prime (649 + a * (649 - a)) :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) (h1 : ¬ Nat.Prime (2 * 650 - 1)) (h2 : ¬ Nat.Prime (3 * 650 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 650 ∧ Nat.Prime (650 + a * (650 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_501 h0 h1 h2
  · exact exists_502 h0 h1 h2
  · exact exists_503 h0 h1 h2
  · exact exists_504 h0 h1 h2
  · exact exists_505 h0 h1 h2
  · exact exists_506 h0 h1 h2
  · exact exists_507 h0 h1 h2
  · exact exists_508 h0 h1 h2
  · exact exists_509 h0 h1 h2
  · exact exists_510 h0 h1 h2
  · exact exists_511 h0 h1 h2
  · exact exists_512 h0 h1 h2
  · exact exists_513 h0 h1 h2
  · exact exists_514 h0 h1 h2
  · exact exists_515 h0 h1 h2
  · exact exists_516 h0 h1 h2
  · exact exists_517 h0 h1 h2
  · exact exists_518 h0 h1 h2
  · exact exists_519 h0 h1 h2
  · exact exists_520 h0 h1 h2
  · exact exists_521 h0 h1 h2
  · exact exists_522 h0 h1 h2
  · exact exists_523 h0 h1 h2
  · exact exists_524 h0 h1 h2
  · exact exists_525 h0 h1 h2
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_526 h0 h1 h2
  · exact exists_527 h0 h1 h2
  · exact exists_528 h0 h1 h2
  · exact exists_529 h0 h1 h2
  · exact exists_530 h0 h1 h2
  · exact exists_531 h0 h1 h2
  · exact exists_532 h0 h1 h2
  · exact exists_533 h0 h1 h2
  · exact exists_534 h0 h1 h2
  · exact exists_535 h0 h1 h2
  · exact exists_536 h0 h1 h2
  · exact exists_537 h0 h1 h2
  · exact exists_538 h0 h1 h2
  · exact exists_539 h0 h1 h2
  · exact exists_540 h0 h1 h2
  · exact exists_541 h0 h1 h2
  · exact exists_542 h0 h1 h2
  · exact exists_543 h0 h1 h2
  · exact exists_544 h0 h1 h2
  · exact exists_545 h0 h1 h2
  · exact exists_546 h0 h1 h2
  · exact exists_547 h0 h1 h2
  · exact exists_548 h0 h1 h2
  · exact exists_549 h0 h1 h2
  · exact exists_550 h0 h1 h2
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_551 h0 h1 h2
  · exact exists_552 h0 h1 h2
  · exact exists_553 h0 h1 h2
  · exact exists_554 h0 h1 h2
  · exact exists_555 h0 h1 h2
  · exact exists_556 h0 h1 h2
  · exact exists_557 h0 h1 h2
  · exact exists_558 h0 h1 h2
  · exact exists_559 h0 h1 h2
  · exact exists_560 h0 h1 h2
  · exact exists_561 h0 h1 h2
  · exact exists_562 h0 h1 h2
  · exact exists_563 h0 h1 h2
  · exact exists_564 h0 h1 h2
  · exact exists_565 h0 h1 h2
  · exact exists_566 h0 h1 h2
  · exact exists_567 h0 h1 h2
  · exact exists_568 h0 h1 h2
  · exact exists_569 h0 h1 h2
  · exact exists_570 h0 h1 h2
  · exact exists_571 h0 h1 h2
  · exact exists_572 h0 h1 h2
  · exact exists_573 h0 h1 h2
  · exact exists_574 h0 h1 h2
  · exact exists_575 h0 h1 h2
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_576 h0 h1 h2
  · exact exists_577 h0 h1 h2
  · exact exists_578 h0 h1 h2
  · exact exists_579 h0 h1 h2
  · exact exists_580 h0 h1 h2
  · exact exists_581 h0 h1 h2
  · exact exists_582 h0 h1 h2
  · exact exists_583 h0 h1 h2
  · exact exists_584 h0 h1 h2
  · exact exists_585 h0 h1 h2
  · exact exists_586 h0 h1 h2
  · exact exists_587 h0 h1 h2
  · exact exists_588 h0 h1 h2
  · exact exists_589 h0 h1 h2
  · exact exists_590 h0 h1 h2
  · exact exists_591 h0 h1 h2
  · exact exists_592 h0 h1 h2
  · exact exists_593 h0 h1 h2
  · exact exists_594 h0 h1 h2
  · exact exists_595 h0 h1 h2
  · exact exists_596 h0 h1 h2
  · exact exists_597 h0 h1 h2
  · exact exists_598 h0 h1 h2
  · exact exists_599 h0 h1 h2
  · exact exists_600 h0 h1 h2
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_601 h0 h1 h2
  · exact exists_602 h0 h1 h2
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0 h1 h2
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1 h2
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1 h2
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0 h1 h2
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0 h1 h2
  exact block_626_650 n h626 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop := ∀ n : ℕ, 650 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1
