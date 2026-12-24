import OMAReductions.R_oeis_a248568_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a248568.R1.H2.R1 at p = 700 (cases in [501, 700]). -/

namespace OMA.R_oeis_a248568_R1_H2_R1_H2_R1

private theorem exists_501 (hp : Nat.Prime 501) (hnp : ¬ (2 * 501 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 501 :=
  by exact absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) (hnp : ¬ (2 * 502 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 502 :=
  by exact absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) (hnp : ¬ (2 * 503 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 503 :=
  ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) (hnp : ¬ (2 * 504 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 504 :=
  by exact absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) (hnp : ¬ (2 * 505 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 505 :=
  by exact absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) (hnp : ¬ (2 * 506 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 506 :=
  by exact absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) (hnp : ¬ (2 * 507 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 507 :=
  by exact absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) (hnp : ¬ (2 * 508 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 508 :=
  by exact absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) (hnp : ¬ (2 * 509 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 509 :=
  ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) (hnp : ¬ (2 * 510 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 510 :=
  by exact absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) (hnp : ¬ (2 * 511 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 511 :=
  by exact absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) (hnp : ¬ (2 * 512 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 512 :=
  by exact absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) (hnp : ¬ (2 * 513 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 513 :=
  by exact absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) (hnp : ¬ (2 * 514 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 514 :=
  by exact absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) (hnp : ¬ (2 * 515 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 515 :=
  by exact absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) (hnp : ¬ (2 * 516 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 516 :=
  by exact absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) (hnp : ¬ (2 * 517 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 517 :=
  by exact absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) (hnp : ¬ (2 * 518 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 518 :=
  by exact absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) (hnp : ¬ (2 * 519 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 519 :=
  by exact absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) (hnp : ¬ (2 * 520 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 520 :=
  by exact absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) (hnp : ¬ (2 * 521 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 521 :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) (hnp : ¬ (2 * 522 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 522 :=
  by exact absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) (hnp : ¬ (2 * 523 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 523 :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) (hnp : ¬ (2 * 524 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 524 :=
  by exact absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) (hnp : ¬ (2 * 525 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 525 :=
  by exact absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) (hnp : ¬ (2 * 526 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 526 :=
  by exact absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) (hnp : ¬ (2 * 527 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 527 :=
  by exact absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) (hnp : ¬ (2 * 528 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 528 :=
  by exact absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) (hnp : ¬ (2 * 529 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 529 :=
  by exact absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) (hnp : ¬ (2 * 530 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 530 :=
  by exact absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) (hnp : ¬ (2 * 531 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 531 :=
  by exact absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) (hnp : ¬ (2 * 532 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 532 :=
  by exact absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) (hnp : ¬ (2 * 533 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 533 :=
  by exact absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) (hnp : ¬ (2 * 534 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 534 :=
  by exact absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) (hnp : ¬ (2 * 535 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 535 :=
  by exact absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) (hnp : ¬ (2 * 536 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 536 :=
  by exact absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) (hnp : ¬ (2 * 537 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 537 :=
  by exact absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) (hnp : ¬ (2 * 538 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 538 :=
  by exact absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) (hnp : ¬ (2 * 539 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 539 :=
  by exact absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) (hnp : ¬ (2 * 540 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 540 :=
  by exact absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) (hnp : ¬ (2 * 541 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 541 :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) (hnp : ¬ (2 * 542 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 542 :=
  by exact absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) (hnp : ¬ (2 * 543 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 543 :=
  by exact absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) (hnp : ¬ (2 * 544 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 544 :=
  by exact absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) (hnp : ¬ (2 * 545 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 545 :=
  by exact absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) (hnp : ¬ (2 * 546 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 546 :=
  by exact absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) (hnp : ¬ (2 * 547 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 547 :=
  by exact absurd (by norm_num : Nat.Prime 1093) hnp
private theorem exists_548 (hp : Nat.Prime 548) (hnp : ¬ (2 * 548 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 548 :=
  by exact absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) (hnp : ¬ (2 * 549 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 549 :=
  by exact absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) (hnp : ¬ (2 * 550 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 550 :=
  by exact absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) (hnp : ¬ (2 * 551 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 551 :=
  by exact absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) (hnp : ¬ (2 * 552 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 552 :=
  by exact absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) (hnp : ¬ (2 * 553 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 553 :=
  by exact absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) (hnp : ¬ (2 * 554 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 554 :=
  by exact absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) (hnp : ¬ (2 * 555 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 555 :=
  by exact absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) (hnp : ¬ (2 * 556 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 556 :=
  by exact absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) (hnp : ¬ (2 * 557 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 557 :=
  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) (hnp : ¬ (2 * 558 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 558 :=
  by exact absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) (hnp : ¬ (2 * 559 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 559 :=
  by exact absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) (hnp : ¬ (2 * 560 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 560 :=
  by exact absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) (hnp : ¬ (2 * 561 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 561 :=
  by exact absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) (hnp : ¬ (2 * 562 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 562 :=
  by exact absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) (hnp : ¬ (2 * 563 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 563 :=
  ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) (hnp : ¬ (2 * 564 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 564 :=
  by exact absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) (hnp : ¬ (2 * 565 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 565 :=
  by exact absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) (hnp : ¬ (2 * 566 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 566 :=
  by exact absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) (hnp : ¬ (2 * 567 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 567 :=
  by exact absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) (hnp : ¬ (2 * 568 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 568 :=
  by exact absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) (hnp : ¬ (2 * 569 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 569 :=
  ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) (hnp : ¬ (2 * 570 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 570 :=
  by exact absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) (hnp : ¬ (2 * 571 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 571 :=
  ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) (hnp : ¬ (2 * 572 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 572 :=
  by exact absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) (hnp : ¬ (2 * 573 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 573 :=
  by exact absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) (hnp : ¬ (2 * 574 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 574 :=
  by exact absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) (hnp : ¬ (2 * 575 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 575 :=
  by exact absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) (hnp : ¬ (2 * 576 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 576 :=
  by exact absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) (hnp : ¬ (2 * 577 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 577 :=
  by exact absurd (by norm_num : Nat.Prime 1153) hnp
private theorem exists_578 (hp : Nat.Prime 578) (hnp : ¬ (2 * 578 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 578 :=
  by exact absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) (hnp : ¬ (2 * 579 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 579 :=
  by exact absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) (hnp : ¬ (2 * 580 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 580 :=
  by exact absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) (hnp : ¬ (2 * 581 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 581 :=
  by exact absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) (hnp : ¬ (2 * 582 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 582 :=
  by exact absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) (hnp : ¬ (2 * 583 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 583 :=
  by exact absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) (hnp : ¬ (2 * 584 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 584 :=
  by exact absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) (hnp : ¬ (2 * 585 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 585 :=
  by exact absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) (hnp : ¬ (2 * 586 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 586 :=
  by exact absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) (hnp : ¬ (2 * 587 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 587 :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) (hnp : ¬ (2 * 588 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 588 :=
  by exact absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) (hnp : ¬ (2 * 589 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 589 :=
  by exact absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) (hnp : ¬ (2 * 590 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 590 :=
  by exact absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) (hnp : ¬ (2 * 591 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 591 :=
  by exact absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) (hnp : ¬ (2 * 592 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 592 :=
  by exact absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) (hnp : ¬ (2 * 593 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 593 :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) (hnp : ¬ (2 * 594 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 594 :=
  by exact absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) (hnp : ¬ (2 * 595 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 595 :=
  by exact absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) (hnp : ¬ (2 * 596 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 596 :=
  by exact absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) (hnp : ¬ (2 * 597 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 597 :=
  by exact absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) (hnp : ¬ (2 * 598 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 598 :=
  by exact absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) (hnp : ¬ (2 * 599 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 599 :=
  ⟨5, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) (hnp : ¬ (2 * 600 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 600 :=
  by exact absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) (hnp : ¬ (2 * 601 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 601 :=
  by exact absurd (by norm_num : Nat.Prime 1201) hnp
private theorem exists_602 (hp : Nat.Prime 602) (hnp : ¬ (2 * 602 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 602 :=
  by exact absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) (hnp : ¬ (2 * 603 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 603 :=
  by exact absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) (hnp : ¬ (2 * 604 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 604 :=
  by exact absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) (hnp : ¬ (2 * 605 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 605 :=
  by exact absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) (hnp : ¬ (2 * 606 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 606 :=
  by exact absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) (hnp : ¬ (2 * 607 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 607 :=
  by exact absurd (by norm_num : Nat.Prime 1213) hnp
private theorem exists_608 (hp : Nat.Prime 608) (hnp : ¬ (2 * 608 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 608 :=
  by exact absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) (hnp : ¬ (2 * 609 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 609 :=
  by exact absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) (hnp : ¬ (2 * 610 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 610 :=
  by exact absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) (hnp : ¬ (2 * 611 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 611 :=
  by exact absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) (hnp : ¬ (2 * 612 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 612 :=
  by exact absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) (hnp : ¬ (2 * 613 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 613 :=
  ⟨3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) (hnp : ¬ (2 * 614 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 614 :=
  by exact absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) (hnp : ¬ (2 * 615 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 615 :=
  by exact absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) (hnp : ¬ (2 * 616 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 616 :=
  by exact absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) (hnp : ¬ (2 * 617 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 617 :=
  ⟨3, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) (hnp : ¬ (2 * 618 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 618 :=
  by exact absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) (hnp : ¬ (2 * 619 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 619 :=
  by exact absurd (by norm_num : Nat.Prime 1237) hnp
private theorem exists_620 (hp : Nat.Prime 620) (hnp : ¬ (2 * 620 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 620 :=
  by exact absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) (hnp : ¬ (2 * 621 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 621 :=
  by exact absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) (hnp : ¬ (2 * 622 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 622 :=
  by exact absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) (hnp : ¬ (2 * 623 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 623 :=
  by exact absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) (hnp : ¬ (2 * 624 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 624 :=
  by exact absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) (hnp : ¬ (2 * 625 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 625 :=
  by exact absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) (hnp : ¬ (2 * 626 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 626 :=
  by exact absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) (hnp : ¬ (2 * 627 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 627 :=
  by exact absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) (hnp : ¬ (2 * 628 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 628 :=
  by exact absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) (hnp : ¬ (2 * 629 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 629 :=
  by exact absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) (hnp : ¬ (2 * 630 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 630 :=
  by exact absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) (hnp : ¬ (2 * 631 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 631 :=
  ⟨3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) (hnp : ¬ (2 * 632 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 632 :=
  by exact absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) (hnp : ¬ (2 * 633 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 633 :=
  by exact absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) (hnp : ¬ (2 * 634 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 634 :=
  by exact absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) (hnp : ¬ (2 * 635 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 635 :=
  by exact absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) (hnp : ¬ (2 * 636 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 636 :=
  by exact absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) (hnp : ¬ (2 * 637 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 637 :=
  by exact absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) (hnp : ¬ (2 * 638 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 638 :=
  by exact absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) (hnp : ¬ (2 * 639 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 639 :=
  by exact absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) (hnp : ¬ (2 * 640 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 640 :=
  by exact absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) (hnp : ¬ (2 * 641 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 641 :=
  ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) (hnp : ¬ (2 * 642 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 642 :=
  by exact absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) (hnp : ¬ (2 * 643 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 643 :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) (hnp : ¬ (2 * 644 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 644 :=
  by exact absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) (hnp : ¬ (2 * 645 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 645 :=
  by exact absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) (hnp : ¬ (2 * 646 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 646 :=
  by exact absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) (hnp : ¬ (2 * 647 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 647 :=
  ⟨3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) (hnp : ¬ (2 * 648 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 648 :=
  by exact absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) (hnp : ¬ (2 * 649 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 649 :=
  by exact absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) (hnp : ¬ (2 * 650 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 650 :=
  by exact absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) (hnp : ¬ (2 * 651 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 651 :=
  by exact absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) (hnp : ¬ (2 * 652 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 652 :=
  by exact absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) (hnp : ¬ (2 * 653 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 653 :=
  ⟨3, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) (hnp : ¬ (2 * 654 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 654 :=
  by exact absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) (hnp : ¬ (2 * 655 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 655 :=
  by exact absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) (hnp : ¬ (2 * 656 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 656 :=
  by exact absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) (hnp : ¬ (2 * 657 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 657 :=
  by exact absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) (hnp : ¬ (2 * 658 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 658 :=
  by exact absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) (hnp : ¬ (2 * 659 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 659 :=
  ⟨11, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hp : Nat.Prime 660) (hnp : ¬ (2 * 660 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 660 :=
  by exact absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) (hnp : ¬ (2 * 661 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 661 :=
  by exact absurd (by norm_num : Nat.Prime 1321) hnp
private theorem exists_662 (hp : Nat.Prime 662) (hnp : ¬ (2 * 662 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 662 :=
  by exact absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) (hnp : ¬ (2 * 663 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 663 :=
  by exact absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) (hnp : ¬ (2 * 664 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 664 :=
  by exact absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) (hnp : ¬ (2 * 665 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 665 :=
  by exact absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) (hnp : ¬ (2 * 666 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 666 :=
  by exact absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) (hnp : ¬ (2 * 667 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 667 :=
  by exact absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) (hnp : ¬ (2 * 668 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 668 :=
  by exact absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) (hnp : ¬ (2 * 669 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 669 :=
  by exact absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) (hnp : ¬ (2 * 670 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 670 :=
  by exact absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) (hnp : ¬ (2 * 671 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 671 :=
  by exact absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) (hnp : ¬ (2 * 672 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 672 :=
  by exact absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) (hnp : ¬ (2 * 673 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 673 :=
  ⟨19, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hp : Nat.Prime 674) (hnp : ¬ (2 * 674 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 674 :=
  by exact absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) (hnp : ¬ (2 * 675 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 675 :=
  by exact absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) (hnp : ¬ (2 * 676 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 676 :=
  by exact absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) (hnp : ¬ (2 * 677 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 677 :=
  ⟨47, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) (hnp : ¬ (2 * 678 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 678 :=
  by exact absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) (hnp : ¬ (2 * 679 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 679 :=
  by exact absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) (hnp : ¬ (2 * 680 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 680 :=
  by exact absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) (hnp : ¬ (2 * 681 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 681 :=
  by exact absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) (hnp : ¬ (2 * 682 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 682 :=
  by exact absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) (hnp : ¬ (2 * 683 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 683 :=
  ⟨5, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hp : Nat.Prime 684) (hnp : ¬ (2 * 684 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 684 :=
  by exact absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) (hnp : ¬ (2 * 685 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 685 :=
  by exact absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) (hnp : ¬ (2 * 686 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 686 :=
  by exact absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) (hnp : ¬ (2 * 687 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 687 :=
  by exact absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) (hnp : ¬ (2 * 688 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 688 :=
  by exact absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) (hnp : ¬ (2 * 689 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 689 :=
  by exact absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) (hnp : ¬ (2 * 690 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 690 :=
  by exact absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) (hnp : ¬ (2 * 691 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 691 :=
  by exact absurd (by norm_num : Nat.Prime 1381) hnp
private theorem exists_692 (hp : Nat.Prime 692) (hnp : ¬ (2 * 692 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 692 :=
  by exact absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) (hnp : ¬ (2 * 693 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 693 :=
  by exact absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) (hnp : ¬ (2 * 694 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 694 :=
  by exact absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) (hnp : ¬ (2 * 695 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 695 :=
  by exact absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) (hnp : ¬ (2 * 696 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 696 :=
  by exact absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) (hnp : ¬ (2 * 697 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 697 :=
  by exact absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) (hnp : ¬ (2 * 698 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 698 :=
  by exact absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) (hnp : ¬ (2 * 699 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 699 :=
  by exact absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) (hnp : ¬ (2 * 700 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 700 :=
  by exact absurd hp (by norm_num)

private theorem block_501_525 (p : ℕ) (hlo : 501 ≤ p) (hhi : p ≤ 525) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_526_550 (p : ℕ) (hlo : 526 ≤ p) (hhi : p ≤ 550) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_551_575 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 575) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_576_600 (p : ℕ) (hlo : 576 ≤ p) (hhi : p ≤ 600) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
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
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1

private theorem of_range (p : ℕ) (hlo : 501 ≤ p) (hN : p ≤ 700) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 526 with h526 | h526
  · exact block_501_525 p hlo (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge p 551 with h551 | h551
  · exact block_526_550 p h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge p 576 with h576 | h576
  · exact block_551_575 p h551 (Nat.lt_succ_iff.mp h576) h0 h1
  rcases Nat.lt_or_ge p 601 with h601 | h601
  · exact block_576_600 p h576 (Nat.lt_succ_iff.mp h601) h0 h1
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p h601 (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge p 651 with h651 | h651
  · exact block_626_650 p h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge p 676 with h676 | h676
  · exact block_651_675 p h651 (Nat.lt_succ_iff.mp h676) h0 h1
  exact block_676_700 p h676 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 500 < p → p ≤ 700 → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop := ∀ p : ℕ, 700 < p → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 501 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H2_R1.H2 := by
  intro h1 h2 p a0 hlo a1
  by_cases hle : p ≤ 700
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a248568_R1_H2_R1_H2_R1
