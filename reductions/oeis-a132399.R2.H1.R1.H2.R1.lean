import OMAReductions.R_oeis_a132399_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H1.R1 at n = 666 (cases in [517, 666]). -/

namespace OMA.R_oeis_a132399_R2_H1_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_517 (he : Even 517) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 517 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_518 (he : Even 518) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 518 :=
  ⟨503, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_519 (he : Even 519) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 519 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_520 (he : Even 520) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 520 :=
  ⟨499, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_521 (he : Even 521) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 521 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_522 (he : Even 522) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 522 :=
  ⟨521, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_523 (he : Even 523) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 523 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_524 (he : Even 524) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 524 :=
  ⟨523, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_525 (he : Even 525) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 525 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_526 (he : Even 526) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 526 :=
  ⟨523, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_527 (he : Even 527) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 527 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_528 (he : Even 528) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 528 :=
  ⟨0, 32, Or.inl rfl, by norm_num [T]⟩
private theorem exists_529 (he : Even 529) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 529 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_530 (he : Even 530) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 530 :=
  ⟨509, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_531 (he : Even 531) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 531 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_532 (he : Even 532) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 532 :=
  ⟨487, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_533 (he : Even 533) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 533 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_534 (he : Even 534) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 534 :=
  ⟨479, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_535 (he : Even 535) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 535 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_536 (he : Even 536) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 536 :=
  ⟨521, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_537 (he : Even 537) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 537 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_538 (he : Even 538) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 538 :=
  ⟨523, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_539 (he : Even 539) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 539 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_540 (he : Even 540) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 540 :=
  ⟨449, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_541 (he : Even 541) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 541 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_542 (he : Even 542) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 542 :=
  ⟨541, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_543 (he : Even 543) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 543 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_544 (he : Even 544) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 544 :=
  ⟨541, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_545 (he : Even 545) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 545 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_546 (he : Even 546) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 546 :=
  ⟨491, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_547 (he : Even 547) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 547 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_548 (he : Even 548) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 548 :=
  ⟨547, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_549 (he : Even 549) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 549 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_550 (he : Even 550) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 550 :=
  ⟨547, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_551 (he : Even 551) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 551 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_552 (he : Even 552) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 552 :=
  ⟨461, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_553 (he : Even 553) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 553 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_554 (he : Even 554) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 554 :=
  ⟨509, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_555 (he : Even 555) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 555 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_556 (he : Even 556) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 556 :=
  ⟨541, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_557 (he : Even 557) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 557 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_558 (he : Even 558) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 558 :=
  ⟨557, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_559 (he : Even 559) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 559 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_560 (he : Even 560) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 560 :=
  ⟨557, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_561 (he : Even 561) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 561 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_562 (he : Even 562) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 562 :=
  ⟨547, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_563 (he : Even 563) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 563 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_564 (he : Even 564) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 564 :=
  ⟨563, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_565 (he : Even 565) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 565 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_566 (he : Even 566) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 566 :=
  ⟨563, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_567 (he : Even 567) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 567 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_568 (he : Even 568) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 568 :=
  ⟨547, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_569 (he : Even 569) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 569 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_570 (he : Even 570) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 570 :=
  ⟨569, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_571 (he : Even 571) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 571 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_572 (he : Even 572) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 572 :=
  ⟨571, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_573 (he : Even 573) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 573 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_574 (he : Even 574) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 574 :=
  ⟨571, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_575 (he : Even 575) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 575 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_576 (he : Even 576) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 576 :=
  ⟨521, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_577 (he : Even 577) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 577 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_578 (he : Even 578) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 578 :=
  ⟨577, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_579 (he : Even 579) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 579 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_580 (he : Even 580) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 580 :=
  ⟨577, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_581 (he : Even 581) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 581 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_582 (he : Even 582) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 582 :=
  ⟨491, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_583 (he : Even 583) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 583 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_584 (he : Even 584) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 584 :=
  ⟨569, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_585 (he : Even 585) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 585 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_586 (he : Even 586) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 586 :=
  ⟨571, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_587 (he : Even 587) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 587 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_588 (he : Even 588) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 588 :=
  ⟨587, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_589 (he : Even 589) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 589 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_590 (he : Even 590) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 590 :=
  ⟨587, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_591 (he : Even 591) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 591 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_592 (he : Even 592) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 592 :=
  ⟨577, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_593 (he : Even 593) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 593 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_594 (he : Even 594) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 594 :=
  ⟨593, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_595 (he : Even 595) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 595 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_596 (he : Even 596) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 596 :=
  ⟨593, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_597 (he : Even 597) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 597 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_598 (he : Even 598) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 598 :=
  ⟨577, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_599 (he : Even 599) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 599 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_600 (he : Even 600) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 600 :=
  ⟨599, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_601 (he : Even 601) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 601 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_602 (he : Even 602) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 602 :=
  ⟨601, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_603 (he : Even 603) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 603 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_604 (he : Even 604) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 604 :=
  ⟨601, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_605 (he : Even 605) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 605 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_606 (he : Even 606) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 606 :=
  ⟨353, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_607 (he : Even 607) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 607 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_608 (he : Even 608) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 608 :=
  ⟨607, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_609 (he : Even 609) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 609 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_610 (he : Even 610) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 610 :=
  ⟨607, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_611 (he : Even 611) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 611 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_612 (he : Even 612) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 612 :=
  ⟨557, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_613 (he : Even 613) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 613 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_614 (he : Even 614) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 614 :=
  ⟨613, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_615 (he : Even 615) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 615 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_616 (he : Even 616) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 616 :=
  ⟨613, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_617 (he : Even 617) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 617 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_618 (he : Even 618) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 618 :=
  ⟨617, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_619 (he : Even 619) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 619 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_620 (he : Even 620) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 620 :=
  ⟨619, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_621 (he : Even 621) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 621 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_622 (he : Even 622) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 622 :=
  ⟨619, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_623 (he : Even 623) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 623 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_624 (he : Even 624) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 624 :=
  ⟨569, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_625 (he : Even 625) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 625 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_626 (he : Even 626) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 626 :=
  ⟨571, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_627 (he : Even 627) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 627 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_628 (he : Even 628) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 628 :=
  ⟨613, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_629 (he : Even 629) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 629 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_630 (he : Even 630) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 630 :=
  ⟨0, 35, Or.inl rfl, by norm_num [T]⟩
private theorem exists_631 (he : Even 631) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 631 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_632 (he : Even 632) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 632 :=
  ⟨631, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_633 (he : Even 633) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 633 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_634 (he : Even 634) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 634 :=
  ⟨631, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_635 (he : Even 635) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 635 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_636 (he : Even 636) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 636 :=
  ⟨383, 22, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_637 (he : Even 637) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 637 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_638 (he : Even 638) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 638 :=
  ⟨617, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_639 (he : Even 639) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 639 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_640 (he : Even 640) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 640 :=
  ⟨619, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_641 (he : Even 641) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 641 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_642 (he : Even 642) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 642 :=
  ⟨641, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_643 (he : Even 643) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 643 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_644 (he : Even 644) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 644 :=
  ⟨643, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_645 (he : Even 645) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 645 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_646 (he : Even 646) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 646 :=
  ⟨643, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_647 (he : Even 647) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 647 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_648 (he : Even 648) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 648 :=
  ⟨647, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_649 (he : Even 649) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 649 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_650 (he : Even 650) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 650 :=
  ⟨647, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_651 (he : Even 651) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 651 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_652 (he : Even 652) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 652 :=
  ⟨631, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_653 (he : Even 653) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 653 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_654 (he : Even 654) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 654 :=
  ⟨653, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_655 (he : Even 655) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 655 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_656 (he : Even 656) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 656 :=
  ⟨653, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_657 (he : Even 657) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 657 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_658 (he : Even 658) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 658 :=
  ⟨643, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_659 (he : Even 659) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 659 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_660 (he : Even 660) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 660 :=
  ⟨659, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_661 (he : Even 661) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 661 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_662 (he : Even 662) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 662 :=
  ⟨661, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_663 (he : Even 663) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 663 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_664 (he : Even 664) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 664 :=
  ⟨661, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_665 (he : Even 665) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 665 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_666 (he : Even 666) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 666 :=
  ⟨71, 34, Or.inr (by norm_num), by norm_num [T]⟩

private theorem block_517_541 (n : ℕ) (hlo : 517 ≤ n) (hhi : n ≤ 541) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
private theorem block_542_566 (n : ℕ) (hlo : 542 ≤ n) (hhi : n ≤ 566) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
private theorem block_567_591 (n : ℕ) (hlo : 567 ≤ n) (hhi : n ≤ 591) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
private theorem block_592_616 (n : ℕ) (hlo : 592 ≤ n) (hhi : n ≤ 616) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
private theorem block_617_641 (n : ℕ) (hlo : 617 ≤ n) (hhi : n ≤ 641) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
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
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
private theorem block_642_666 (n : ℕ) (hlo : 642 ≤ n) (hhi : n ≤ 666) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0

private theorem of_range (n : ℕ) (hlo : 517 ≤ n) (hN : n ≤ 666) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 542 with h542 | h542
  · exact block_517_541 n hlo (Nat.lt_succ_iff.mp h542) h0
  rcases Nat.lt_or_ge n 567 with h567 | h567
  · exact block_542_566 n h542 (Nat.lt_succ_iff.mp h567) h0
  rcases Nat.lt_or_ge n 592 with h592 | h592
  · exact block_567_591 n h567 (Nat.lt_succ_iff.mp h592) h0
  rcases Nat.lt_or_ge n 617 with h617 | h617
  · exact block_592_616 n h592 (Nat.lt_succ_iff.mp h617) h0
  rcases Nat.lt_or_ge n 642 with h642 | h642
  · exact block_617_641 n h617 (Nat.lt_succ_iff.mp h642) h0
  exact block_642_666 n h642 hN h0

def H1 : Prop := ∀ n : ℕ, 516 < n → n ≤ 666 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 666 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 517 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 666
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H1_R1_H2_R1
