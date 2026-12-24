import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1
import Mathlib

/-
  Every x with 514 ≤ x ≤ 663: if x is odd some 0 < j with 2j < x has x^2 + 2j prime.
  The leftover is every x > 663.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1

private theorem exists_514 (ho : Odd 514) : ∃ j : ℕ, 0 < j ∧ 2*j < 514 ∧ (514^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_515 (ho : Odd 515) : ∃ j : ℕ, 0 < j ∧ 2*j < 515 ∧ (515^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (ho : Odd 516) : ∃ j : ℕ, 0 < j ∧ 2*j < 516 ∧ (516^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_517 (ho : Odd 517) : ∃ j : ℕ, 0 < j ∧ 2*j < 517 ∧ (517^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (ho : Odd 518) : ∃ j : ℕ, 0 < j ∧ 2*j < 518 ∧ (518^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_519 (ho : Odd 519) : ∃ j : ℕ, 0 < j ∧ 2*j < 519 ∧ (519^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (ho : Odd 520) : ∃ j : ℕ, 0 < j ∧ 2*j < 520 ∧ (520^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_521 (ho : Odd 521) : ∃ j : ℕ, 0 < j ∧ 2*j < 521 ∧ (521^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (ho : Odd 522) : ∃ j : ℕ, 0 < j ∧ 2*j < 522 ∧ (522^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_523 (ho : Odd 523) : ∃ j : ℕ, 0 < j ∧ 2*j < 523 ∧ (523^2+2*j).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (ho : Odd 524) : ∃ j : ℕ, 0 < j ∧ 2*j < 524 ∧ (524^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_525 (ho : Odd 525) : ∃ j : ℕ, 0 < j ∧ 2*j < 525 ∧ (525^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (ho : Odd 526) : ∃ j : ℕ, 0 < j ∧ 2*j < 526 ∧ (526^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_527 (ho : Odd 527) : ∃ j : ℕ, 0 < j ∧ 2*j < 527 ∧ (527^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (ho : Odd 528) : ∃ j : ℕ, 0 < j ∧ 2*j < 528 ∧ (528^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_529 (ho : Odd 529) : ∃ j : ℕ, 0 < j ∧ 2*j < 529 ∧ (529^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (ho : Odd 530) : ∃ j : ℕ, 0 < j ∧ 2*j < 530 ∧ (530^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_531 (ho : Odd 531) : ∃ j : ℕ, 0 < j ∧ 2*j < 531 ∧ (531^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (ho : Odd 532) : ∃ j : ℕ, 0 < j ∧ 2*j < 532 ∧ (532^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_533 (ho : Odd 533) : ∃ j : ℕ, 0 < j ∧ 2*j < 533 ∧ (533^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (ho : Odd 534) : ∃ j : ℕ, 0 < j ∧ 2*j < 534 ∧ (534^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_535 (ho : Odd 535) : ∃ j : ℕ, 0 < j ∧ 2*j < 535 ∧ (535^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (ho : Odd 536) : ∃ j : ℕ, 0 < j ∧ 2*j < 536 ∧ (536^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_537 (ho : Odd 537) : ∃ j : ℕ, 0 < j ∧ 2*j < 537 ∧ (537^2+2*j).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (ho : Odd 538) : ∃ j : ℕ, 0 < j ∧ 2*j < 538 ∧ (538^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_539 (ho : Odd 539) : ∃ j : ℕ, 0 < j ∧ 2*j < 539 ∧ (539^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (ho : Odd 540) : ∃ j : ℕ, 0 < j ∧ 2*j < 540 ∧ (540^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_541 (ho : Odd 541) : ∃ j : ℕ, 0 < j ∧ 2*j < 541 ∧ (541^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (ho : Odd 542) : ∃ j : ℕ, 0 < j ∧ 2*j < 542 ∧ (542^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_543 (ho : Odd 543) : ∃ j : ℕ, 0 < j ∧ 2*j < 543 ∧ (543^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (ho : Odd 544) : ∃ j : ℕ, 0 < j ∧ 2*j < 544 ∧ (544^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_545 (ho : Odd 545) : ∃ j : ℕ, 0 < j ∧ 2*j < 545 ∧ (545^2+2*j).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (ho : Odd 546) : ∃ j : ℕ, 0 < j ∧ 2*j < 546 ∧ (546^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_547 (ho : Odd 547) : ∃ j : ℕ, 0 < j ∧ 2*j < 547 ∧ (547^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (ho : Odd 548) : ∃ j : ℕ, 0 < j ∧ 2*j < 548 ∧ (548^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_549 (ho : Odd 549) : ∃ j : ℕ, 0 < j ∧ 2*j < 549 ∧ (549^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (ho : Odd 550) : ∃ j : ℕ, 0 < j ∧ 2*j < 550 ∧ (550^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_551 (ho : Odd 551) : ∃ j : ℕ, 0 < j ∧ 2*j < 551 ∧ (551^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (ho : Odd 552) : ∃ j : ℕ, 0 < j ∧ 2*j < 552 ∧ (552^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_553 (ho : Odd 553) : ∃ j : ℕ, 0 < j ∧ 2*j < 553 ∧ (553^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (ho : Odd 554) : ∃ j : ℕ, 0 < j ∧ 2*j < 554 ∧ (554^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_555 (ho : Odd 555) : ∃ j : ℕ, 0 < j ∧ 2*j < 555 ∧ (555^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (ho : Odd 556) : ∃ j : ℕ, 0 < j ∧ 2*j < 556 ∧ (556^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_557 (ho : Odd 557) : ∃ j : ℕ, 0 < j ∧ 2*j < 557 ∧ (557^2+2*j).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (ho : Odd 558) : ∃ j : ℕ, 0 < j ∧ 2*j < 558 ∧ (558^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_559 (ho : Odd 559) : ∃ j : ℕ, 0 < j ∧ 2*j < 559 ∧ (559^2+2*j).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (ho : Odd 560) : ∃ j : ℕ, 0 < j ∧ 2*j < 560 ∧ (560^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_561 (ho : Odd 561) : ∃ j : ℕ, 0 < j ∧ 2*j < 561 ∧ (561^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (ho : Odd 562) : ∃ j : ℕ, 0 < j ∧ 2*j < 562 ∧ (562^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_563 (ho : Odd 563) : ∃ j : ℕ, 0 < j ∧ 2*j < 563 ∧ (563^2+2*j).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (ho : Odd 564) : ∃ j : ℕ, 0 < j ∧ 2*j < 564 ∧ (564^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_565 (ho : Odd 565) : ∃ j : ℕ, 0 < j ∧ 2*j < 565 ∧ (565^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (ho : Odd 566) : ∃ j : ℕ, 0 < j ∧ 2*j < 566 ∧ (566^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_567 (ho : Odd 567) : ∃ j : ℕ, 0 < j ∧ 2*j < 567 ∧ (567^2+2*j).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (ho : Odd 568) : ∃ j : ℕ, 0 < j ∧ 2*j < 568 ∧ (568^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_569 (ho : Odd 569) : ∃ j : ℕ, 0 < j ∧ 2*j < 569 ∧ (569^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (ho : Odd 570) : ∃ j : ℕ, 0 < j ∧ 2*j < 570 ∧ (570^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_571 (ho : Odd 571) : ∃ j : ℕ, 0 < j ∧ 2*j < 571 ∧ (571^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (ho : Odd 572) : ∃ j : ℕ, 0 < j ∧ 2*j < 572 ∧ (572^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_573 (ho : Odd 573) : ∃ j : ℕ, 0 < j ∧ 2*j < 573 ∧ (573^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (ho : Odd 574) : ∃ j : ℕ, 0 < j ∧ 2*j < 574 ∧ (574^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_575 (ho : Odd 575) : ∃ j : ℕ, 0 < j ∧ 2*j < 575 ∧ (575^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (ho : Odd 576) : ∃ j : ℕ, 0 < j ∧ 2*j < 576 ∧ (576^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_577 (ho : Odd 577) : ∃ j : ℕ, 0 < j ∧ 2*j < 577 ∧ (577^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (ho : Odd 578) : ∃ j : ℕ, 0 < j ∧ 2*j < 578 ∧ (578^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_579 (ho : Odd 579) : ∃ j : ℕ, 0 < j ∧ 2*j < 579 ∧ (579^2+2*j).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (ho : Odd 580) : ∃ j : ℕ, 0 < j ∧ 2*j < 580 ∧ (580^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_581 (ho : Odd 581) : ∃ j : ℕ, 0 < j ∧ 2*j < 581 ∧ (581^2+2*j).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (ho : Odd 582) : ∃ j : ℕ, 0 < j ∧ 2*j < 582 ∧ (582^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_583 (ho : Odd 583) : ∃ j : ℕ, 0 < j ∧ 2*j < 583 ∧ (583^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (ho : Odd 584) : ∃ j : ℕ, 0 < j ∧ 2*j < 584 ∧ (584^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_585 (ho : Odd 585) : ∃ j : ℕ, 0 < j ∧ 2*j < 585 ∧ (585^2+2*j).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (ho : Odd 586) : ∃ j : ℕ, 0 < j ∧ 2*j < 586 ∧ (586^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_587 (ho : Odd 587) : ∃ j : ℕ, 0 < j ∧ 2*j < 587 ∧ (587^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (ho : Odd 588) : ∃ j : ℕ, 0 < j ∧ 2*j < 588 ∧ (588^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_589 (ho : Odd 589) : ∃ j : ℕ, 0 < j ∧ 2*j < 589 ∧ (589^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (ho : Odd 590) : ∃ j : ℕ, 0 < j ∧ 2*j < 590 ∧ (590^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_591 (ho : Odd 591) : ∃ j : ℕ, 0 < j ∧ 2*j < 591 ∧ (591^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (ho : Odd 592) : ∃ j : ℕ, 0 < j ∧ 2*j < 592 ∧ (592^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_593 (ho : Odd 593) : ∃ j : ℕ, 0 < j ∧ 2*j < 593 ∧ (593^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (ho : Odd 594) : ∃ j : ℕ, 0 < j ∧ 2*j < 594 ∧ (594^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_595 (ho : Odd 595) : ∃ j : ℕ, 0 < j ∧ 2*j < 595 ∧ (595^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (ho : Odd 596) : ∃ j : ℕ, 0 < j ∧ 2*j < 596 ∧ (596^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_597 (ho : Odd 597) : ∃ j : ℕ, 0 < j ∧ 2*j < 597 ∧ (597^2+2*j).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (ho : Odd 598) : ∃ j : ℕ, 0 < j ∧ 2*j < 598 ∧ (598^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_599 (ho : Odd 599) : ∃ j : ℕ, 0 < j ∧ 2*j < 599 ∧ (599^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (ho : Odd 600) : ∃ j : ℕ, 0 < j ∧ 2*j < 600 ∧ (600^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_601 (ho : Odd 601) : ∃ j : ℕ, 0 < j ∧ 2*j < 601 ∧ (601^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (ho : Odd 602) : ∃ j : ℕ, 0 < j ∧ 2*j < 602 ∧ (602^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_603 (ho : Odd 603) : ∃ j : ℕ, 0 < j ∧ 2*j < 603 ∧ (603^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (ho : Odd 604) : ∃ j : ℕ, 0 < j ∧ 2*j < 604 ∧ (604^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_605 (ho : Odd 605) : ∃ j : ℕ, 0 < j ∧ 2*j < 605 ∧ (605^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (ho : Odd 606) : ∃ j : ℕ, 0 < j ∧ 2*j < 606 ∧ (606^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_607 (ho : Odd 607) : ∃ j : ℕ, 0 < j ∧ 2*j < 607 ∧ (607^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (ho : Odd 608) : ∃ j : ℕ, 0 < j ∧ 2*j < 608 ∧ (608^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_609 (ho : Odd 609) : ∃ j : ℕ, 0 < j ∧ 2*j < 609 ∧ (609^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (ho : Odd 610) : ∃ j : ℕ, 0 < j ∧ 2*j < 610 ∧ (610^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_611 (ho : Odd 611) : ∃ j : ℕ, 0 < j ∧ 2*j < 611 ∧ (611^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (ho : Odd 612) : ∃ j : ℕ, 0 < j ∧ 2*j < 612 ∧ (612^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_613 (ho : Odd 613) : ∃ j : ℕ, 0 < j ∧ 2*j < 613 ∧ (613^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (ho : Odd 614) : ∃ j : ℕ, 0 < j ∧ 2*j < 614 ∧ (614^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_615 (ho : Odd 615) : ∃ j : ℕ, 0 < j ∧ 2*j < 615 ∧ (615^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (ho : Odd 616) : ∃ j : ℕ, 0 < j ∧ 2*j < 616 ∧ (616^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_617 (ho : Odd 617) : ∃ j : ℕ, 0 < j ∧ 2*j < 617 ∧ (617^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (ho : Odd 618) : ∃ j : ℕ, 0 < j ∧ 2*j < 618 ∧ (618^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_619 (ho : Odd 619) : ∃ j : ℕ, 0 < j ∧ 2*j < 619 ∧ (619^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (ho : Odd 620) : ∃ j : ℕ, 0 < j ∧ 2*j < 620 ∧ (620^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_621 (ho : Odd 621) : ∃ j : ℕ, 0 < j ∧ 2*j < 621 ∧ (621^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (ho : Odd 622) : ∃ j : ℕ, 0 < j ∧ 2*j < 622 ∧ (622^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_623 (ho : Odd 623) : ∃ j : ℕ, 0 < j ∧ 2*j < 623 ∧ (623^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (ho : Odd 624) : ∃ j : ℕ, 0 < j ∧ 2*j < 624 ∧ (624^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_625 (ho : Odd 625) : ∃ j : ℕ, 0 < j ∧ 2*j < 625 ∧ (625^2+2*j).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (ho : Odd 626) : ∃ j : ℕ, 0 < j ∧ 2*j < 626 ∧ (626^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_627 (ho : Odd 627) : ∃ j : ℕ, 0 < j ∧ 2*j < 627 ∧ (627^2+2*j).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (ho : Odd 628) : ∃ j : ℕ, 0 < j ∧ 2*j < 628 ∧ (628^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_629 (ho : Odd 629) : ∃ j : ℕ, 0 < j ∧ 2*j < 629 ∧ (629^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (ho : Odd 630) : ∃ j : ℕ, 0 < j ∧ 2*j < 630 ∧ (630^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_631 (ho : Odd 631) : ∃ j : ℕ, 0 < j ∧ 2*j < 631 ∧ (631^2+2*j).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (ho : Odd 632) : ∃ j : ℕ, 0 < j ∧ 2*j < 632 ∧ (632^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_633 (ho : Odd 633) : ∃ j : ℕ, 0 < j ∧ 2*j < 633 ∧ (633^2+2*j).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (ho : Odd 634) : ∃ j : ℕ, 0 < j ∧ 2*j < 634 ∧ (634^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_635 (ho : Odd 635) : ∃ j : ℕ, 0 < j ∧ 2*j < 635 ∧ (635^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (ho : Odd 636) : ∃ j : ℕ, 0 < j ∧ 2*j < 636 ∧ (636^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_637 (ho : Odd 637) : ∃ j : ℕ, 0 < j ∧ 2*j < 637 ∧ (637^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (ho : Odd 638) : ∃ j : ℕ, 0 < j ∧ 2*j < 638 ∧ (638^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_639 (ho : Odd 639) : ∃ j : ℕ, 0 < j ∧ 2*j < 639 ∧ (639^2+2*j).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (ho : Odd 640) : ∃ j : ℕ, 0 < j ∧ 2*j < 640 ∧ (640^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_641 (ho : Odd 641) : ∃ j : ℕ, 0 < j ∧ 2*j < 641 ∧ (641^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (ho : Odd 642) : ∃ j : ℕ, 0 < j ∧ 2*j < 642 ∧ (642^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_643 (ho : Odd 643) : ∃ j : ℕ, 0 < j ∧ 2*j < 643 ∧ (643^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (ho : Odd 644) : ∃ j : ℕ, 0 < j ∧ 2*j < 644 ∧ (644^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_645 (ho : Odd 645) : ∃ j : ℕ, 0 < j ∧ 2*j < 645 ∧ (645^2+2*j).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (ho : Odd 646) : ∃ j : ℕ, 0 < j ∧ 2*j < 646 ∧ (646^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_647 (ho : Odd 647) : ∃ j : ℕ, 0 < j ∧ 2*j < 647 ∧ (647^2+2*j).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (ho : Odd 648) : ∃ j : ℕ, 0 < j ∧ 2*j < 648 ∧ (648^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_649 (ho : Odd 649) : ∃ j : ℕ, 0 < j ∧ 2*j < 649 ∧ (649^2+2*j).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (ho : Odd 650) : ∃ j : ℕ, 0 < j ∧ 2*j < 650 ∧ (650^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_651 (ho : Odd 651) : ∃ j : ℕ, 0 < j ∧ 2*j < 651 ∧ (651^2+2*j).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (ho : Odd 652) : ∃ j : ℕ, 0 < j ∧ 2*j < 652 ∧ (652^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_653 (ho : Odd 653) : ∃ j : ℕ, 0 < j ∧ 2*j < 653 ∧ (653^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (ho : Odd 654) : ∃ j : ℕ, 0 < j ∧ 2*j < 654 ∧ (654^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_655 (ho : Odd 655) : ∃ j : ℕ, 0 < j ∧ 2*j < 655 ∧ (655^2+2*j).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (ho : Odd 656) : ∃ j : ℕ, 0 < j ∧ 2*j < 656 ∧ (656^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_657 (ho : Odd 657) : ∃ j : ℕ, 0 < j ∧ 2*j < 657 ∧ (657^2+2*j).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (ho : Odd 658) : ∃ j : ℕ, 0 < j ∧ 2*j < 658 ∧ (658^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_659 (ho : Odd 659) : ∃ j : ℕ, 0 < j ∧ 2*j < 659 ∧ (659^2+2*j).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (ho : Odd 660) : ∃ j : ℕ, 0 < j ∧ 2*j < 660 ∧ (660^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_661 (ho : Odd 661) : ∃ j : ℕ, 0 < j ∧ 2*j < 661 ∧ (661^2+2*j).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (ho : Odd 662) : ∃ j : ℕ, 0 < j ∧ 2*j < 662 ∧ (662^2+2*j).Prime :=
  absurd ho (by decide)
private theorem exists_663 (ho : Odd 663) : ∃ j : ℕ, 0 < j ∧ 2*j < 663 ∧ (663^2+2*j).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_514_533 (x : ℕ) (hlo : 514 ≤ x) (hhi : x ≤ 533) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_514 ho
  · exact exists_515 ho
  · exact exists_516 ho
  · exact exists_517 ho
  · exact exists_518 ho
  · exact exists_519 ho
  · exact exists_520 ho
  · exact exists_521 ho
  · exact exists_522 ho
  · exact exists_523 ho
  · exact exists_524 ho
  · exact exists_525 ho
  · exact exists_526 ho
  · exact exists_527 ho
  · exact exists_528 ho
  · exact exists_529 ho
  · exact exists_530 ho
  · exact exists_531 ho
  · exact exists_532 ho
  · exact exists_533 ho
private theorem exists_block_534_553 (x : ℕ) (hlo : 534 ≤ x) (hhi : x ≤ 553) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_534 ho
  · exact exists_535 ho
  · exact exists_536 ho
  · exact exists_537 ho
  · exact exists_538 ho
  · exact exists_539 ho
  · exact exists_540 ho
  · exact exists_541 ho
  · exact exists_542 ho
  · exact exists_543 ho
  · exact exists_544 ho
  · exact exists_545 ho
  · exact exists_546 ho
  · exact exists_547 ho
  · exact exists_548 ho
  · exact exists_549 ho
  · exact exists_550 ho
  · exact exists_551 ho
  · exact exists_552 ho
  · exact exists_553 ho
private theorem exists_block_554_573 (x : ℕ) (hlo : 554 ≤ x) (hhi : x ≤ 573) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_554 ho
  · exact exists_555 ho
  · exact exists_556 ho
  · exact exists_557 ho
  · exact exists_558 ho
  · exact exists_559 ho
  · exact exists_560 ho
  · exact exists_561 ho
  · exact exists_562 ho
  · exact exists_563 ho
  · exact exists_564 ho
  · exact exists_565 ho
  · exact exists_566 ho
  · exact exists_567 ho
  · exact exists_568 ho
  · exact exists_569 ho
  · exact exists_570 ho
  · exact exists_571 ho
  · exact exists_572 ho
  · exact exists_573 ho
private theorem exists_block_574_593 (x : ℕ) (hlo : 574 ≤ x) (hhi : x ≤ 593) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_574 ho
  · exact exists_575 ho
  · exact exists_576 ho
  · exact exists_577 ho
  · exact exists_578 ho
  · exact exists_579 ho
  · exact exists_580 ho
  · exact exists_581 ho
  · exact exists_582 ho
  · exact exists_583 ho
  · exact exists_584 ho
  · exact exists_585 ho
  · exact exists_586 ho
  · exact exists_587 ho
  · exact exists_588 ho
  · exact exists_589 ho
  · exact exists_590 ho
  · exact exists_591 ho
  · exact exists_592 ho
  · exact exists_593 ho
private theorem exists_block_594_613 (x : ℕ) (hlo : 594 ≤ x) (hhi : x ≤ 613) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_594 ho
  · exact exists_595 ho
  · exact exists_596 ho
  · exact exists_597 ho
  · exact exists_598 ho
  · exact exists_599 ho
  · exact exists_600 ho
  · exact exists_601 ho
  · exact exists_602 ho
  · exact exists_603 ho
  · exact exists_604 ho
  · exact exists_605 ho
  · exact exists_606 ho
  · exact exists_607 ho
  · exact exists_608 ho
  · exact exists_609 ho
  · exact exists_610 ho
  · exact exists_611 ho
  · exact exists_612 ho
  · exact exists_613 ho
private theorem exists_block_614_633 (x : ℕ) (hlo : 614 ≤ x) (hhi : x ≤ 633) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_614 ho
  · exact exists_615 ho
  · exact exists_616 ho
  · exact exists_617 ho
  · exact exists_618 ho
  · exact exists_619 ho
  · exact exists_620 ho
  · exact exists_621 ho
  · exact exists_622 ho
  · exact exists_623 ho
  · exact exists_624 ho
  · exact exists_625 ho
  · exact exists_626 ho
  · exact exists_627 ho
  · exact exists_628 ho
  · exact exists_629 ho
  · exact exists_630 ho
  · exact exists_631 ho
  · exact exists_632 ho
  · exact exists_633 ho
private theorem exists_block_634_653 (x : ℕ) (hlo : 634 ≤ x) (hhi : x ≤ 653) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_634 ho
  · exact exists_635 ho
  · exact exists_636 ho
  · exact exists_637 ho
  · exact exists_638 ho
  · exact exists_639 ho
  · exact exists_640 ho
  · exact exists_641 ho
  · exact exists_642 ho
  · exact exists_643 ho
  · exact exists_644 ho
  · exact exists_645 ho
  · exact exists_646 ho
  · exact exists_647 ho
  · exact exists_648 ho
  · exact exists_649 ho
  · exact exists_650 ho
  · exact exists_651 ho
  · exact exists_652 ho
  · exact exists_653 ho
private theorem exists_block_654_663 (x : ℕ) (hlo : 654 ≤ x) (hhi : x ≤ 663) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · exact exists_654 ho
  · exact exists_655 ho
  · exact exists_656 ho
  · exact exists_657 ho
  · exact exists_658 ho
  · exact exists_659 ho
  · exact exists_660 ho
  · exact exists_661 ho
  · exact exists_662 ho
  · exact exists_663 ho

private theorem exists_of_range (x : ℕ) (hn : 513 < x) (hN : x ≤ 663) (ho : Odd x) :
    ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  rcases Nat.lt_or_ge x 534 with h534 | h534
  · exact exists_block_514_533 x (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h534) ho
  rcases Nat.lt_or_ge x 554 with h554 | h554
  · exact exists_block_534_553 x h534 (Nat.lt_succ_iff.mp h554) ho
  rcases Nat.lt_or_ge x 574 with h574 | h574
  · exact exists_block_554_573 x h554 (Nat.lt_succ_iff.mp h574) ho
  rcases Nat.lt_or_ge x 594 with h594 | h594
  · exact exists_block_574_593 x h574 (Nat.lt_succ_iff.mp h594) ho
  rcases Nat.lt_or_ge x 614 with h614 | h614
  · exact exists_block_594_613 x h594 (Nat.lt_succ_iff.mp h614) ho
  rcases Nat.lt_or_ge x 634 with h634 | h634
  · exact exists_block_614_633 x h614 (Nat.lt_succ_iff.mp h634) ho
  rcases Nat.lt_or_ge x 654 with h654 | h654
  · exact exists_block_634_653 x h634 (Nat.lt_succ_iff.mp h654) ho
  exact exists_block_654_663 x h654 hN ho

def H1 : Prop :=
  ∀ x : ℕ, 513 < x → x ≤ 663 → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

def H2 : Prop :=
  ∀ x : ℕ, 663 < x → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

theorem H1_holds : H1 := by
  intro x hn hN ho
  exact exists_of_range x hn hN ho

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 x hl ho
  rcases Nat.lt_or_ge 663 x with h | h
  · exact h2 x h ho
  · exact h1 x hl h ho

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1
