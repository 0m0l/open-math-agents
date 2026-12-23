import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1
import Mathlib

/-
  Every x with 514 ≤ x ≤ 663: if x is even some 2j + 1 < x has x^2 + (2j + 1) prime.
  The leftover is every x > 663.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1

private theorem exists_514 (he : Even 514) : ∃ j : ℕ, 2*j+1 < 514 ∧ (514^2+(2*j+1)).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : ∃ j : ℕ, 2*j+1 < 515 ∧ (515^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) : ∃ j : ℕ, 2*j+1 < 516 ∧ (516^2+(2*j+1)).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : ∃ j : ℕ, 2*j+1 < 517 ∧ (517^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) : ∃ j : ℕ, 2*j+1 < 518 ∧ (518^2+(2*j+1)).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : ∃ j : ℕ, 2*j+1 < 519 ∧ (519^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) : ∃ j : ℕ, 2*j+1 < 520 ∧ (520^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : ∃ j : ℕ, 2*j+1 < 521 ∧ (521^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) : ∃ j : ℕ, 2*j+1 < 522 ∧ (522^2+(2*j+1)).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : ∃ j : ℕ, 2*j+1 < 523 ∧ (523^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) : ∃ j : ℕ, 2*j+1 < 524 ∧ (524^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : ∃ j : ℕ, 2*j+1 < 525 ∧ (525^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) : ∃ j : ℕ, 2*j+1 < 526 ∧ (526^2+(2*j+1)).Prime :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : ∃ j : ℕ, 2*j+1 < 527 ∧ (527^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) : ∃ j : ℕ, 2*j+1 < 528 ∧ (528^2+(2*j+1)).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : ∃ j : ℕ, 2*j+1 < 529 ∧ (529^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) : ∃ j : ℕ, 2*j+1 < 530 ∧ (530^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : ∃ j : ℕ, 2*j+1 < 531 ∧ (531^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) : ∃ j : ℕ, 2*j+1 < 532 ∧ (532^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : ∃ j : ℕ, 2*j+1 < 533 ∧ (533^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) : ∃ j : ℕ, 2*j+1 < 534 ∧ (534^2+(2*j+1)).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : ∃ j : ℕ, 2*j+1 < 535 ∧ (535^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) : ∃ j : ℕ, 2*j+1 < 536 ∧ (536^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : ∃ j : ℕ, 2*j+1 < 537 ∧ (537^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) : ∃ j : ℕ, 2*j+1 < 538 ∧ (538^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : ∃ j : ℕ, 2*j+1 < 539 ∧ (539^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) : ∃ j : ℕ, 2*j+1 < 540 ∧ (540^2+(2*j+1)).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : ∃ j : ℕ, 2*j+1 < 541 ∧ (541^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) : ∃ j : ℕ, 2*j+1 < 542 ∧ (542^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : ∃ j : ℕ, 2*j+1 < 543 ∧ (543^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) : ∃ j : ℕ, 2*j+1 < 544 ∧ (544^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : ∃ j : ℕ, 2*j+1 < 545 ∧ (545^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) : ∃ j : ℕ, 2*j+1 < 546 ∧ (546^2+(2*j+1)).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : ∃ j : ℕ, 2*j+1 < 547 ∧ (547^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) : ∃ j : ℕ, 2*j+1 < 548 ∧ (548^2+(2*j+1)).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : ∃ j : ℕ, 2*j+1 < 549 ∧ (549^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) : ∃ j : ℕ, 2*j+1 < 550 ∧ (550^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : ∃ j : ℕ, 2*j+1 < 551 ∧ (551^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) : ∃ j : ℕ, 2*j+1 < 552 ∧ (552^2+(2*j+1)).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : ∃ j : ℕ, 2*j+1 < 553 ∧ (553^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) : ∃ j : ℕ, 2*j+1 < 554 ∧ (554^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : ∃ j : ℕ, 2*j+1 < 555 ∧ (555^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) : ∃ j : ℕ, 2*j+1 < 556 ∧ (556^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : ∃ j : ℕ, 2*j+1 < 557 ∧ (557^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) : ∃ j : ℕ, 2*j+1 < 558 ∧ (558^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : ∃ j : ℕ, 2*j+1 < 559 ∧ (559^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) : ∃ j : ℕ, 2*j+1 < 560 ∧ (560^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : ∃ j : ℕ, 2*j+1 < 561 ∧ (561^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) : ∃ j : ℕ, 2*j+1 < 562 ∧ (562^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : ∃ j : ℕ, 2*j+1 < 563 ∧ (563^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) : ∃ j : ℕ, 2*j+1 < 564 ∧ (564^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : ∃ j : ℕ, 2*j+1 < 565 ∧ (565^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) : ∃ j : ℕ, 2*j+1 < 566 ∧ (566^2+(2*j+1)).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : ∃ j : ℕ, 2*j+1 < 567 ∧ (567^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) : ∃ j : ℕ, 2*j+1 < 568 ∧ (568^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : ∃ j : ℕ, 2*j+1 < 569 ∧ (569^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) : ∃ j : ℕ, 2*j+1 < 570 ∧ (570^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : ∃ j : ℕ, 2*j+1 < 571 ∧ (571^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) : ∃ j : ℕ, 2*j+1 < 572 ∧ (572^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : ∃ j : ℕ, 2*j+1 < 573 ∧ (573^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) : ∃ j : ℕ, 2*j+1 < 574 ∧ (574^2+(2*j+1)).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : ∃ j : ℕ, 2*j+1 < 575 ∧ (575^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) : ∃ j : ℕ, 2*j+1 < 576 ∧ (576^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : ∃ j : ℕ, 2*j+1 < 577 ∧ (577^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) : ∃ j : ℕ, 2*j+1 < 578 ∧ (578^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : ∃ j : ℕ, 2*j+1 < 579 ∧ (579^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) : ∃ j : ℕ, 2*j+1 < 580 ∧ (580^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : ∃ j : ℕ, 2*j+1 < 581 ∧ (581^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) : ∃ j : ℕ, 2*j+1 < 582 ∧ (582^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : ∃ j : ℕ, 2*j+1 < 583 ∧ (583^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) : ∃ j : ℕ, 2*j+1 < 584 ∧ (584^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : ∃ j : ℕ, 2*j+1 < 585 ∧ (585^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) : ∃ j : ℕ, 2*j+1 < 586 ∧ (586^2+(2*j+1)).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : ∃ j : ℕ, 2*j+1 < 587 ∧ (587^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) : ∃ j : ℕ, 2*j+1 < 588 ∧ (588^2+(2*j+1)).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : ∃ j : ℕ, 2*j+1 < 589 ∧ (589^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) : ∃ j : ℕ, 2*j+1 < 590 ∧ (590^2+(2*j+1)).Prime :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : ∃ j : ℕ, 2*j+1 < 591 ∧ (591^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) : ∃ j : ℕ, 2*j+1 < 592 ∧ (592^2+(2*j+1)).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : ∃ j : ℕ, 2*j+1 < 593 ∧ (593^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) : ∃ j : ℕ, 2*j+1 < 594 ∧ (594^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : ∃ j : ℕ, 2*j+1 < 595 ∧ (595^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) : ∃ j : ℕ, 2*j+1 < 596 ∧ (596^2+(2*j+1)).Prime :=
  ⟨22, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : ∃ j : ℕ, 2*j+1 < 597 ∧ (597^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) : ∃ j : ℕ, 2*j+1 < 598 ∧ (598^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : ∃ j : ℕ, 2*j+1 < 599 ∧ (599^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) : ∃ j : ℕ, 2*j+1 < 600 ∧ (600^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) : ∃ j : ℕ, 2*j+1 < 601 ∧ (601^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) : ∃ j : ℕ, 2*j+1 < 602 ∧ (602^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ j : ℕ, 2*j+1 < 603 ∧ (603^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) : ∃ j : ℕ, 2*j+1 < 604 ∧ (604^2+(2*j+1)).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ j : ℕ, 2*j+1 < 605 ∧ (605^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) : ∃ j : ℕ, 2*j+1 < 606 ∧ (606^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ j : ℕ, 2*j+1 < 607 ∧ (607^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) : ∃ j : ℕ, 2*j+1 < 608 ∧ (608^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ j : ℕ, 2*j+1 < 609 ∧ (609^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) : ∃ j : ℕ, 2*j+1 < 610 ∧ (610^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ j : ℕ, 2*j+1 < 611 ∧ (611^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) : ∃ j : ℕ, 2*j+1 < 612 ∧ (612^2+(2*j+1)).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ j : ℕ, 2*j+1 < 613 ∧ (613^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) : ∃ j : ℕ, 2*j+1 < 614 ∧ (614^2+(2*j+1)).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ j : ℕ, 2*j+1 < 615 ∧ (615^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) : ∃ j : ℕ, 2*j+1 < 616 ∧ (616^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ j : ℕ, 2*j+1 < 617 ∧ (617^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) : ∃ j : ℕ, 2*j+1 < 618 ∧ (618^2+(2*j+1)).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ j : ℕ, 2*j+1 < 619 ∧ (619^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) : ∃ j : ℕ, 2*j+1 < 620 ∧ (620^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ j : ℕ, 2*j+1 < 621 ∧ (621^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) : ∃ j : ℕ, 2*j+1 < 622 ∧ (622^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ j : ℕ, 2*j+1 < 623 ∧ (623^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) : ∃ j : ℕ, 2*j+1 < 624 ∧ (624^2+(2*j+1)).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ j : ℕ, 2*j+1 < 625 ∧ (625^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) : ∃ j : ℕ, 2*j+1 < 626 ∧ (626^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ j : ℕ, 2*j+1 < 627 ∧ (627^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) : ∃ j : ℕ, 2*j+1 < 628 ∧ (628^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ j : ℕ, 2*j+1 < 629 ∧ (629^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) : ∃ j : ℕ, 2*j+1 < 630 ∧ (630^2+(2*j+1)).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ j : ℕ, 2*j+1 < 631 ∧ (631^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) : ∃ j : ℕ, 2*j+1 < 632 ∧ (632^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ j : ℕ, 2*j+1 < 633 ∧ (633^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) : ∃ j : ℕ, 2*j+1 < 634 ∧ (634^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ j : ℕ, 2*j+1 < 635 ∧ (635^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) : ∃ j : ℕ, 2*j+1 < 636 ∧ (636^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ j : ℕ, 2*j+1 < 637 ∧ (637^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) : ∃ j : ℕ, 2*j+1 < 638 ∧ (638^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ j : ℕ, 2*j+1 < 639 ∧ (639^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) : ∃ j : ℕ, 2*j+1 < 640 ∧ (640^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ j : ℕ, 2*j+1 < 641 ∧ (641^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) : ∃ j : ℕ, 2*j+1 < 642 ∧ (642^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ j : ℕ, 2*j+1 < 643 ∧ (643^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) : ∃ j : ℕ, 2*j+1 < 644 ∧ (644^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ j : ℕ, 2*j+1 < 645 ∧ (645^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) : ∃ j : ℕ, 2*j+1 < 646 ∧ (646^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ j : ℕ, 2*j+1 < 647 ∧ (647^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) : ∃ j : ℕ, 2*j+1 < 648 ∧ (648^2+(2*j+1)).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ j : ℕ, 2*j+1 < 649 ∧ (649^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) : ∃ j : ℕ, 2*j+1 < 650 ∧ (650^2+(2*j+1)).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_651 (he : Even 651) : ∃ j : ℕ, 2*j+1 < 651 ∧ (651^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) : ∃ j : ℕ, 2*j+1 < 652 ∧ (652^2+(2*j+1)).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_653 (he : Even 653) : ∃ j : ℕ, 2*j+1 < 653 ∧ (653^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) : ∃ j : ℕ, 2*j+1 < 654 ∧ (654^2+(2*j+1)).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_655 (he : Even 655) : ∃ j : ℕ, 2*j+1 < 655 ∧ (655^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) : ∃ j : ℕ, 2*j+1 < 656 ∧ (656^2+(2*j+1)).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) : ∃ j : ℕ, 2*j+1 < 657 ∧ (657^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) : ∃ j : ℕ, 2*j+1 < 658 ∧ (658^2+(2*j+1)).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) : ∃ j : ℕ, 2*j+1 < 659 ∧ (659^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) : ∃ j : ℕ, 2*j+1 < 660 ∧ (660^2+(2*j+1)).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_661 (he : Even 661) : ∃ j : ℕ, 2*j+1 < 661 ∧ (661^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) : ∃ j : ℕ, 2*j+1 < 662 ∧ (662^2+(2*j+1)).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) : ∃ j : ℕ, 2*j+1 < 663 ∧ (663^2+(2*j+1)).Prime :=
  absurd he (by decide)
private theorem exists_block_514_533 (x : ℕ) (hlo : 514 ≤ x) (hhi : x ≤ 533) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_514 he
  · exact exists_515 he
  · exact exists_516 he
  · exact exists_517 he
  · exact exists_518 he
  · exact exists_519 he
  · exact exists_520 he
  · exact exists_521 he
  · exact exists_522 he
  · exact exists_523 he
  · exact exists_524 he
  · exact exists_525 he
  · exact exists_526 he
  · exact exists_527 he
  · exact exists_528 he
  · exact exists_529 he
  · exact exists_530 he
  · exact exists_531 he
  · exact exists_532 he
  · exact exists_533 he
private theorem exists_block_534_553 (x : ℕ) (hlo : 534 ≤ x) (hhi : x ≤ 553) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_534 he
  · exact exists_535 he
  · exact exists_536 he
  · exact exists_537 he
  · exact exists_538 he
  · exact exists_539 he
  · exact exists_540 he
  · exact exists_541 he
  · exact exists_542 he
  · exact exists_543 he
  · exact exists_544 he
  · exact exists_545 he
  · exact exists_546 he
  · exact exists_547 he
  · exact exists_548 he
  · exact exists_549 he
  · exact exists_550 he
  · exact exists_551 he
  · exact exists_552 he
  · exact exists_553 he
private theorem exists_block_554_573 (x : ℕ) (hlo : 554 ≤ x) (hhi : x ≤ 573) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_554 he
  · exact exists_555 he
  · exact exists_556 he
  · exact exists_557 he
  · exact exists_558 he
  · exact exists_559 he
  · exact exists_560 he
  · exact exists_561 he
  · exact exists_562 he
  · exact exists_563 he
  · exact exists_564 he
  · exact exists_565 he
  · exact exists_566 he
  · exact exists_567 he
  · exact exists_568 he
  · exact exists_569 he
  · exact exists_570 he
  · exact exists_571 he
  · exact exists_572 he
  · exact exists_573 he
private theorem exists_block_574_593 (x : ℕ) (hlo : 574 ≤ x) (hhi : x ≤ 593) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_574 he
  · exact exists_575 he
  · exact exists_576 he
  · exact exists_577 he
  · exact exists_578 he
  · exact exists_579 he
  · exact exists_580 he
  · exact exists_581 he
  · exact exists_582 he
  · exact exists_583 he
  · exact exists_584 he
  · exact exists_585 he
  · exact exists_586 he
  · exact exists_587 he
  · exact exists_588 he
  · exact exists_589 he
  · exact exists_590 he
  · exact exists_591 he
  · exact exists_592 he
  · exact exists_593 he
private theorem exists_block_594_613 (x : ℕ) (hlo : 594 ≤ x) (hhi : x ≤ 613) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_594 he
  · exact exists_595 he
  · exact exists_596 he
  · exact exists_597 he
  · exact exists_598 he
  · exact exists_599 he
  · exact exists_600 he
  · exact exists_601 he
  · exact exists_602 he
  · exact exists_603 he
  · exact exists_604 he
  · exact exists_605 he
  · exact exists_606 he
  · exact exists_607 he
  · exact exists_608 he
  · exact exists_609 he
  · exact exists_610 he
  · exact exists_611 he
  · exact exists_612 he
  · exact exists_613 he
private theorem exists_block_614_633 (x : ℕ) (hlo : 614 ≤ x) (hhi : x ≤ 633) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_614 he
  · exact exists_615 he
  · exact exists_616 he
  · exact exists_617 he
  · exact exists_618 he
  · exact exists_619 he
  · exact exists_620 he
  · exact exists_621 he
  · exact exists_622 he
  · exact exists_623 he
  · exact exists_624 he
  · exact exists_625 he
  · exact exists_626 he
  · exact exists_627 he
  · exact exists_628 he
  · exact exists_629 he
  · exact exists_630 he
  · exact exists_631 he
  · exact exists_632 he
  · exact exists_633 he
private theorem exists_block_634_653 (x : ℕ) (hlo : 634 ≤ x) (hhi : x ≤ 653) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_634 he
  · exact exists_635 he
  · exact exists_636 he
  · exact exists_637 he
  · exact exists_638 he
  · exact exists_639 he
  · exact exists_640 he
  · exact exists_641 he
  · exact exists_642 he
  · exact exists_643 he
  · exact exists_644 he
  · exact exists_645 he
  · exact exists_646 he
  · exact exists_647 he
  · exact exists_648 he
  · exact exists_649 he
  · exact exists_650 he
  · exact exists_651 he
  · exact exists_652 he
  · exact exists_653 he
private theorem exists_block_654_663 (x : ℕ) (hlo : 654 ≤ x) (hhi : x ≤ 663) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  interval_cases x
  · exact exists_654 he
  · exact exists_655 he
  · exact exists_656 he
  · exact exists_657 he
  · exact exists_658 he
  · exact exists_659 he
  · exact exists_660 he
  · exact exists_661 he
  · exact exists_662 he
  · exact exists_663 he

private theorem exists_of_range (x : ℕ) (hn : 513 < x) (hN : x ≤ 663) (he : Even x) :
    ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime := by
  rcases Nat.lt_or_ge x 534 with h534 | h534
  · exact exists_block_514_533 x (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h534) he
  rcases Nat.lt_or_ge x 554 with h554 | h554
  · exact exists_block_534_553 x h534 (Nat.lt_succ_iff.mp h554) he
  rcases Nat.lt_or_ge x 574 with h574 | h574
  · exact exists_block_554_573 x h554 (Nat.lt_succ_iff.mp h574) he
  rcases Nat.lt_or_ge x 594 with h594 | h594
  · exact exists_block_574_593 x h574 (Nat.lt_succ_iff.mp h594) he
  rcases Nat.lt_or_ge x 614 with h614 | h614
  · exact exists_block_594_613 x h594 (Nat.lt_succ_iff.mp h614) he
  rcases Nat.lt_or_ge x 634 with h634 | h634
  · exact exists_block_614_633 x h614 (Nat.lt_succ_iff.mp h634) he
  rcases Nat.lt_or_ge x 654 with h654 | h654
  · exact exists_block_634_653 x h634 (Nat.lt_succ_iff.mp h654) he
  exact exists_block_654_663 x h654 hN he

def H1 : Prop :=
  ∀ x : ℕ, 513 < x → x ≤ 663 → Even x → ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime

def H2 : Prop :=
  ∀ x : ℕ, 663 < x → Even x → ∃ j : ℕ, 2*j+1 < x ∧ (x^2+(2*j+1)).Prime

theorem H1_holds : H1 := by
  intro x hn hN he
  exact exists_of_range x hn hN he

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 x hl he
  rcases Nat.lt_or_ge 663 x with h | h
  · exact h2 x h he
  · exact h1 x hl h he

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1
