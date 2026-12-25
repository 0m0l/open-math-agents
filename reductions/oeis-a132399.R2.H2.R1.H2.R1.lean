import OMAReductions.R_oeis_a132399_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H2.R1 at n = 666 (cases in [517, 666]). -/

namespace OMA.R_oeis_a132399_R2_H2_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_517 (ho : Odd 517) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 517 :=
  ⟨439, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_518 (ho : Odd 518) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 518 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_519 (ho : Odd 519) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 519 :=
  ⟨509, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_520 (ho : Odd 520) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 520 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_521 (ho : Odd 521) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 521 :=
  ⟨521, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_522 (ho : Odd 522) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 522 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_523 (ho : Odd 523) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 523 :=
  ⟨523, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_524 (ho : Odd 524) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 524 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_525 (ho : Odd 525) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 525 :=
  ⟨389, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_526 (ho : Odd 526) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 526 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_527 (ho : Odd 527) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 527 :=
  ⟨521, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_528 (ho : Odd 528) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 528 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_529 (ho : Odd 529) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 529 :=
  ⟨523, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_530 (ho : Odd 530) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 530 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_531 (ho : Odd 531) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 531 :=
  ⟨521, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_532 (ho : Odd 532) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 532 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_533 (ho : Odd 533) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 533 :=
  ⟨523, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_534 (ho : Odd 534) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 534 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_535 (ho : Odd 535) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 535 :=
  ⟨499, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_536 (ho : Odd 536) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 536 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_537 (ho : Odd 537) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 537 :=
  ⟨509, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_538 (ho : Odd 538) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 538 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_539 (ho : Odd 539) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 539 :=
  ⟨503, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_540 (ho : Odd 540) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 540 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_541 (ho : Odd 541) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 541 :=
  ⟨541, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_542 (ho : Odd 542) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 542 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_543 (ho : Odd 543) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 543 :=
  ⟨353, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_544 (ho : Odd 544) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 544 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_545 (ho : Odd 545) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 545 :=
  ⟨509, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_546 (ho : Odd 546) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 546 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_547 (ho : Odd 547) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 547 :=
  ⟨547, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_548 (ho : Odd 548) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 548 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_549 (ho : Odd 549) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 549 :=
  ⟨521, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_550 (ho : Odd 550) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 550 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_551 (ho : Odd 551) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 551 :=
  ⟨541, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_552 (ho : Odd 552) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 552 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_553 (ho : Odd 553) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 553 :=
  ⟨547, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_554 (ho : Odd 554) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 554 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_555 (ho : Odd 555) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 555 :=
  ⟨419, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_556 (ho : Odd 556) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 556 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_557 (ho : Odd 557) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 557 :=
  ⟨557, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_558 (ho : Odd 558) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 558 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_559 (ho : Odd 559) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 559 :=
  ⟨523, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_560 (ho : Odd 560) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 560 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_561 (ho : Odd 561) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 561 :=
  ⟨0, 33, Or.inl rfl, by norm_num [T]⟩
private theorem exists_562 (ho : Odd 562) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 562 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_563 (ho : Odd 563) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 563 :=
  ⟨563, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_564 (ho : Odd 564) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 564 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_565 (ho : Odd 565) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 565 :=
  ⟨499, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_566 (ho : Odd 566) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 566 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_567 (ho : Odd 567) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 567 :=
  ⟨557, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_568 (ho : Odd 568) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 568 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_569 (ho : Odd 569) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 569 :=
  ⟨569, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_570 (ho : Odd 570) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 570 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_571 (ho : Odd 571) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 571 :=
  ⟨571, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_572 (ho : Odd 572) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 572 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_573 (ho : Odd 573) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 573 :=
  ⟨563, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_574 (ho : Odd 574) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 574 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_575 (ho : Odd 575) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 575 :=
  ⟨569, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_576 (ho : Odd 576) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 576 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_577 (ho : Odd 577) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 577 :=
  ⟨577, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_578 (ho : Odd 578) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 578 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_579 (ho : Odd 579) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 579 :=
  ⟨569, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_580 (ho : Odd 580) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 580 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_581 (ho : Odd 581) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 581 :=
  ⟨571, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_582 (ho : Odd 582) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 582 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_583 (ho : Odd 583) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 583 :=
  ⟨577, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_584 (ho : Odd 584) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 584 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_585 (ho : Odd 585) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 585 :=
  ⟨557, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_586 (ho : Odd 586) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 586 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_587 (ho : Odd 587) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 587 :=
  ⟨587, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_588 (ho : Odd 588) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 588 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_589 (ho : Odd 589) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 589 :=
  ⟨523, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_590 (ho : Odd 590) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 590 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_591 (ho : Odd 591) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 591 :=
  ⟨563, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_592 (ho : Odd 592) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 592 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_593 (ho : Odd 593) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 593 :=
  ⟨593, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_594 (ho : Odd 594) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 594 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_595 (ho : Odd 595) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 595 :=
  ⟨67, 32, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_596 (ho : Odd 596) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 596 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_597 (ho : Odd 597) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 597 :=
  ⟨587, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_598 (ho : Odd 598) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 598 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_599 (ho : Odd 599) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 599 :=
  ⟨599, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_600 (ho : Odd 600) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 600 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_601 (ho : Odd 601) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 601 :=
  ⟨601, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_602 (ho : Odd 602) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 602 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_603 (ho : Odd 603) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 603 :=
  ⟨593, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_604 (ho : Odd 604) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 604 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_605 (ho : Odd 605) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 605 :=
  ⟨599, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_606 (ho : Odd 606) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 606 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_607 (ho : Odd 607) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 607 :=
  ⟨607, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_608 (ho : Odd 608) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 608 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_609 (ho : Odd 609) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 609 :=
  ⟨599, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_610 (ho : Odd 610) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 610 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_611 (ho : Odd 611) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 611 :=
  ⟨601, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_612 (ho : Odd 612) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 612 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_613 (ho : Odd 613) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 613 :=
  ⟨613, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_614 (ho : Odd 614) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 614 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_615 (ho : Odd 615) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 615 :=
  ⟨587, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_616 (ho : Odd 616) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 616 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_617 (ho : Odd 617) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 617 :=
  ⟨617, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_618 (ho : Odd 618) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 618 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_619 (ho : Odd 619) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 619 :=
  ⟨619, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_620 (ho : Odd 620) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 620 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_621 (ho : Odd 621) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 621 :=
  ⟨593, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_622 (ho : Odd 622) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 622 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_623 (ho : Odd 623) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 623 :=
  ⟨617, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_624 (ho : Odd 624) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 624 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_625 (ho : Odd 625) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 625 :=
  ⟨619, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_626 (ho : Odd 626) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 626 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_627 (ho : Odd 627) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 627 :=
  ⟨617, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_628 (ho : Odd 628) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 628 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_629 (ho : Odd 629) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 629 :=
  ⟨619, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_630 (ho : Odd 630) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 630 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_631 (ho : Odd 631) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 631 :=
  ⟨631, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_632 (ho : Odd 632) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 632 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_633 (ho : Odd 633) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 633 :=
  ⟨443, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_634 (ho : Odd 634) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 634 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_635 (ho : Odd 635) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 635 :=
  ⟨607, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_636 (ho : Odd 636) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 636 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_637 (ho : Odd 637) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 637 :=
  ⟨631, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_638 (ho : Odd 638) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 638 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_639 (ho : Odd 639) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 639 :=
  ⟨503, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_640 (ho : Odd 640) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 640 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_641 (ho : Odd 641) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 641 :=
  ⟨641, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_642 (ho : Odd 642) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 642 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_643 (ho : Odd 643) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 643 :=
  ⟨643, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_644 (ho : Odd 644) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 644 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_645 (ho : Odd 645) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 645 :=
  ⟨617, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_646 (ho : Odd 646) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 646 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_647 (ho : Odd 647) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 647 :=
  ⟨647, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_648 (ho : Odd 648) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 648 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_649 (ho : Odd 649) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 649 :=
  ⟨643, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_650 (ho : Odd 650) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 650 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_651 (ho : Odd 651) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 651 :=
  ⟨641, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_652 (ho : Odd 652) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 652 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_653 (ho : Odd 653) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 653 :=
  ⟨653, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_654 (ho : Odd 654) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 654 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_655 (ho : Odd 655) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 655 :=
  ⟨619, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_656 (ho : Odd 656) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 656 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_657 (ho : Odd 657) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 657 :=
  ⟨647, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_658 (ho : Odd 658) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 658 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_659 (ho : Odd 659) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 659 :=
  ⟨659, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_660 (ho : Odd 660) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 660 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_661 (ho : Odd 661) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 661 :=
  ⟨661, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_662 (ho : Odd 662) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 662 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_663 (ho : Odd 663) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 663 :=
  ⟨653, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_664 (ho : Odd 664) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 664 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_665 (ho : Odd 665) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 665 :=
  ⟨659, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_666 (ho : Odd 666) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 666 :=
  by rcases ho with ⟨j, hj⟩; omega

private theorem block_517_541 (n : ℕ) (hlo : 517 ≤ n) (hhi : n ≤ 541) (h0 : Odd n) :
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
private theorem block_542_566 (n : ℕ) (hlo : 542 ≤ n) (hhi : n ≤ 566) (h0 : Odd n) :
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
private theorem block_567_591 (n : ℕ) (hlo : 567 ≤ n) (hhi : n ≤ 591) (h0 : Odd n) :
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
private theorem block_592_616 (n : ℕ) (hlo : 592 ≤ n) (hhi : n ≤ 616) (h0 : Odd n) :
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
private theorem block_617_641 (n : ℕ) (hlo : 617 ≤ n) (hhi : n ≤ 641) (h0 : Odd n) :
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
private theorem block_642_666 (n : ℕ) (hlo : 642 ≤ n) (hhi : n ≤ 666) (h0 : Odd n) :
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

private theorem of_range (n : ℕ) (hlo : 517 ≤ n) (hN : n ≤ 666) (h0 : Odd n) :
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

def H1 : Prop := ∀ n : ℕ, 516 < n → n ≤ 666 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 666 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 517 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 666
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H2_R1_H2_R1
