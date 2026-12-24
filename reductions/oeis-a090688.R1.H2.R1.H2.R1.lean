import OMAReductions.R_oeis_a090688_R1_H2_R1
import Mathlib

/-
  Every k with 550 < k ≤ 700 satisfies the leftover claim of oeis-a090688.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (400 < k ≤ 550).
  The leftover is every k > 700.
-/

namespace OMA.R_oeis_a090688_R1_H2_R1_H2_R1

private theorem exists_551 (hs : ¬ (2 < 551 ∧ IsSquare 551)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (551 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_552 (hs : ¬ (2 < 552 ∧ IsSquare 552)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (552 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_553 (hs : ¬ (2 < 553 ∧ IsSquare 553)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (553 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_554 (hs : ¬ (2 < 554 ∧ IsSquare 554)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (554 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_555 (hs : ¬ (2 < 555 ∧ IsSquare 555)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (555 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_556 (hs : ¬ (2 < 556 ∧ IsSquare 556)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (556 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_557 (hs : ¬ (2 < 557 ∧ IsSquare 557)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (557 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_558 (hs : ¬ (2 < 558 ∧ IsSquare 558)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (558 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_559 (hs : ¬ (2 < 559 ∧ IsSquare 559)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (559 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_560 (hs : ¬ (2 < 560 ∧ IsSquare 560)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (560 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_561 (hs : ¬ (2 < 561 ∧ IsSquare 561)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (561 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_562 (hs : ¬ (2 < 562 ∧ IsSquare 562)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (562 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_563 (hs : ¬ (2 < 563 ∧ IsSquare 563)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (563 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_564 (hs : ¬ (2 < 564 ∧ IsSquare 564)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (564 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_565 (hs : ¬ (2 < 565 ∧ IsSquare 565)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (565 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_566 (hs : ¬ (2 < 566 ∧ IsSquare 566)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (566 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_567 (hs : ¬ (2 < 567 ∧ IsSquare 567)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (567 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_568 (hs : ¬ (2 < 568 ∧ IsSquare 568)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (568 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_569 (hs : ¬ (2 < 569 ∧ IsSquare 569)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (569 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_570 (hs : ¬ (2 < 570 ∧ IsSquare 570)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (570 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_571 (hs : ¬ (2 < 571 ∧ IsSquare 571)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (571 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_572 (hs : ¬ (2 < 572 ∧ IsSquare 572)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (572 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_573 (hs : ¬ (2 < 573 ∧ IsSquare 573)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (573 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_574 (hs : ¬ (2 < 574 ∧ IsSquare 574)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (574 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_575 (hs : ¬ (2 < 575 ∧ IsSquare 575)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (575 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_576 (hs : ¬ (2 < 576 ∧ IsSquare 576)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (576 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨24, by norm_num⟩⟩).elim
private theorem exists_577 (hs : ¬ (2 < 577 ∧ IsSquare 577)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (577 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_578 (hs : ¬ (2 < 578 ∧ IsSquare 578)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (578 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_579 (hs : ¬ (2 < 579 ∧ IsSquare 579)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (579 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_580 (hs : ¬ (2 < 580 ∧ IsSquare 580)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (580 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_581 (hs : ¬ (2 < 581 ∧ IsSquare 581)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (581 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_582 (hs : ¬ (2 < 582 ∧ IsSquare 582)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (582 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_583 (hs : ¬ (2 < 583 ∧ IsSquare 583)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (583 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_584 (hs : ¬ (2 < 584 ∧ IsSquare 584)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (584 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_585 (hs : ¬ (2 < 585 ∧ IsSquare 585)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (585 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_586 (hs : ¬ (2 < 586 ∧ IsSquare 586)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (586 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_587 (hs : ¬ (2 < 587 ∧ IsSquare 587)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (587 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_588 (hs : ¬ (2 < 588 ∧ IsSquare 588)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (588 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_589 (hs : ¬ (2 < 589 ∧ IsSquare 589)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (589 * x ^ 2 - 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_590 (hs : ¬ (2 < 590 ∧ IsSquare 590)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (590 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_591 (hs : ¬ (2 < 591 ∧ IsSquare 591)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (591 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_592 (hs : ¬ (2 < 592 ∧ IsSquare 592)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (592 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_593 (hs : ¬ (2 < 593 ∧ IsSquare 593)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (593 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_594 (hs : ¬ (2 < 594 ∧ IsSquare 594)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (594 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_595 (hs : ¬ (2 < 595 ∧ IsSquare 595)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (595 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_596 (hs : ¬ (2 < 596 ∧ IsSquare 596)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (596 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_597 (hs : ¬ (2 < 597 ∧ IsSquare 597)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (597 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_598 (hs : ¬ (2 < 598 ∧ IsSquare 598)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (598 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_599 (hs : ¬ (2 < 599 ∧ IsSquare 599)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (599 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_600 (hs : ¬ (2 < 600 ∧ IsSquare 600)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (600 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_601 (hs : ¬ (2 < 601 ∧ IsSquare 601)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (601 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_602 (hs : ¬ (2 < 602 ∧ IsSquare 602)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (602 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_603 (hs : ¬ (2 < 603 ∧ IsSquare 603)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (603 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_604 (hs : ¬ (2 < 604 ∧ IsSquare 604)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (604 * x ^ 2 - 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_605 (hs : ¬ (2 < 605 ∧ IsSquare 605)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (605 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_606 (hs : ¬ (2 < 606 ∧ IsSquare 606)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (606 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_607 (hs : ¬ (2 < 607 ∧ IsSquare 607)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (607 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_608 (hs : ¬ (2 < 608 ∧ IsSquare 608)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (608 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_609 (hs : ¬ (2 < 609 ∧ IsSquare 609)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (609 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_610 (hs : ¬ (2 < 610 ∧ IsSquare 610)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (610 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_611 (hs : ¬ (2 < 611 ∧ IsSquare 611)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (611 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_612 (hs : ¬ (2 < 612 ∧ IsSquare 612)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (612 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_613 (hs : ¬ (2 < 613 ∧ IsSquare 613)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (613 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_614 (hs : ¬ (2 < 614 ∧ IsSquare 614)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (614 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_615 (hs : ¬ (2 < 615 ∧ IsSquare 615)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (615 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_616 (hs : ¬ (2 < 616 ∧ IsSquare 616)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (616 * x ^ 2 - 1) :=
  ⟨15, by norm_num, by norm_num⟩
private theorem exists_617 (hs : ¬ (2 < 617 ∧ IsSquare 617)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (617 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_618 (hs : ¬ (2 < 618 ∧ IsSquare 618)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (618 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_619 (hs : ¬ (2 < 619 ∧ IsSquare 619)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (619 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_620 (hs : ¬ (2 < 620 ∧ IsSquare 620)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (620 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_621 (hs : ¬ (2 < 621 ∧ IsSquare 621)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (621 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_622 (hs : ¬ (2 < 622 ∧ IsSquare 622)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (622 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_623 (hs : ¬ (2 < 623 ∧ IsSquare 623)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (623 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_624 (hs : ¬ (2 < 624 ∧ IsSquare 624)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (624 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_625 (hs : ¬ (2 < 625 ∧ IsSquare 625)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (625 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨25, by norm_num⟩⟩).elim
private theorem exists_626 (hs : ¬ (2 < 626 ∧ IsSquare 626)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (626 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_627 (hs : ¬ (2 < 627 ∧ IsSquare 627)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (627 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_628 (hs : ¬ (2 < 628 ∧ IsSquare 628)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (628 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_629 (hs : ¬ (2 < 629 ∧ IsSquare 629)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (629 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_630 (hs : ¬ (2 < 630 ∧ IsSquare 630)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (630 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_631 (hs : ¬ (2 < 631 ∧ IsSquare 631)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (631 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_632 (hs : ¬ (2 < 632 ∧ IsSquare 632)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (632 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_633 (hs : ¬ (2 < 633 ∧ IsSquare 633)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (633 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_634 (hs : ¬ (2 < 634 ∧ IsSquare 634)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (634 * x ^ 2 - 1) :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_635 (hs : ¬ (2 < 635 ∧ IsSquare 635)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (635 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_636 (hs : ¬ (2 < 636 ∧ IsSquare 636)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (636 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_637 (hs : ¬ (2 < 637 ∧ IsSquare 637)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (637 * x ^ 2 - 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_638 (hs : ¬ (2 < 638 ∧ IsSquare 638)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (638 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_639 (hs : ¬ (2 < 639 ∧ IsSquare 639)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (639 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_640 (hs : ¬ (2 < 640 ∧ IsSquare 640)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (640 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_641 (hs : ¬ (2 < 641 ∧ IsSquare 641)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (641 * x ^ 2 - 1) :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_642 (hs : ¬ (2 < 642 ∧ IsSquare 642)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (642 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_643 (hs : ¬ (2 < 643 ∧ IsSquare 643)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (643 * x ^ 2 - 1) :=
  ⟨54, by norm_num, by norm_num⟩
private theorem exists_644 (hs : ¬ (2 < 644 ∧ IsSquare 644)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (644 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_645 (hs : ¬ (2 < 645 ∧ IsSquare 645)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (645 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_646 (hs : ¬ (2 < 646 ∧ IsSquare 646)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (646 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_647 (hs : ¬ (2 < 647 ∧ IsSquare 647)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (647 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_648 (hs : ¬ (2 < 648 ∧ IsSquare 648)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (648 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_649 (hs : ¬ (2 < 649 ∧ IsSquare 649)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (649 * x ^ 2 - 1) :=
  ⟨24, by norm_num, by norm_num⟩
private theorem exists_650 (hs : ¬ (2 < 650 ∧ IsSquare 650)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (650 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_651 (hs : ¬ (2 < 651 ∧ IsSquare 651)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (651 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_652 (hs : ¬ (2 < 652 ∧ IsSquare 652)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (652 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_653 (hs : ¬ (2 < 653 ∧ IsSquare 653)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (653 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_654 (hs : ¬ (2 < 654 ∧ IsSquare 654)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (654 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_655 (hs : ¬ (2 < 655 ∧ IsSquare 655)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (655 * x ^ 2 - 1) :=
  ⟨36, by norm_num, by norm_num⟩
private theorem exists_656 (hs : ¬ (2 < 656 ∧ IsSquare 656)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (656 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_657 (hs : ¬ (2 < 657 ∧ IsSquare 657)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (657 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_658 (hs : ¬ (2 < 658 ∧ IsSquare 658)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (658 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_659 (hs : ¬ (2 < 659 ∧ IsSquare 659)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (659 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_660 (hs : ¬ (2 < 660 ∧ IsSquare 660)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (660 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_661 (hs : ¬ (2 < 661 ∧ IsSquare 661)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (661 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_662 (hs : ¬ (2 < 662 ∧ IsSquare 662)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (662 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_663 (hs : ¬ (2 < 663 ∧ IsSquare 663)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (663 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_664 (hs : ¬ (2 < 664 ∧ IsSquare 664)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (664 * x ^ 2 - 1) :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_665 (hs : ¬ (2 < 665 ∧ IsSquare 665)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (665 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_666 (hs : ¬ (2 < 666 ∧ IsSquare 666)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (666 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_667 (hs : ¬ (2 < 667 ∧ IsSquare 667)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (667 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_668 (hs : ¬ (2 < 668 ∧ IsSquare 668)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (668 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_669 (hs : ¬ (2 < 669 ∧ IsSquare 669)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (669 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_670 (hs : ¬ (2 < 670 ∧ IsSquare 670)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (670 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_671 (hs : ¬ (2 < 671 ∧ IsSquare 671)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (671 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_672 (hs : ¬ (2 < 672 ∧ IsSquare 672)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (672 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_673 (hs : ¬ (2 < 673 ∧ IsSquare 673)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (673 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_674 (hs : ¬ (2 < 674 ∧ IsSquare 674)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (674 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_675 (hs : ¬ (2 < 675 ∧ IsSquare 675)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (675 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_676 (hs : ¬ (2 < 676 ∧ IsSquare 676)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (676 * x ^ 2 - 1) :=
  (hs ⟨by norm_num, ⟨26, by norm_num⟩⟩).elim
private theorem exists_677 (hs : ¬ (2 < 677 ∧ IsSquare 677)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (677 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_678 (hs : ¬ (2 < 678 ∧ IsSquare 678)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (678 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_679 (hs : ¬ (2 < 679 ∧ IsSquare 679)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (679 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_680 (hs : ¬ (2 < 680 ∧ IsSquare 680)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (680 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_681 (hs : ¬ (2 < 681 ∧ IsSquare 681)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (681 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_682 (hs : ¬ (2 < 682 ∧ IsSquare 682)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (682 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_683 (hs : ¬ (2 < 683 ∧ IsSquare 683)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (683 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_684 (hs : ¬ (2 < 684 ∧ IsSquare 684)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (684 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_685 (hs : ¬ (2 < 685 ∧ IsSquare 685)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (685 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_686 (hs : ¬ (2 < 686 ∧ IsSquare 686)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (686 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_687 (hs : ¬ (2 < 687 ∧ IsSquare 687)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (687 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_688 (hs : ¬ (2 < 688 ∧ IsSquare 688)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (688 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_689 (hs : ¬ (2 < 689 ∧ IsSquare 689)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (689 * x ^ 2 - 1) :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_690 (hs : ¬ (2 < 690 ∧ IsSquare 690)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (690 * x ^ 2 - 1) :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_691 (hs : ¬ (2 < 691 ∧ IsSquare 691)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (691 * x ^ 2 - 1) :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_692 (hs : ¬ (2 < 692 ∧ IsSquare 692)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (692 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_693 (hs : ¬ (2 < 693 ∧ IsSquare 693)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (693 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_694 (hs : ¬ (2 < 694 ∧ IsSquare 694)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (694 * x ^ 2 - 1) :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_695 (hs : ¬ (2 < 695 ∧ IsSquare 695)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (695 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_696 (hs : ¬ (2 < 696 ∧ IsSquare 696)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (696 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_697 (hs : ¬ (2 < 697 ∧ IsSquare 697)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (697 * x ^ 2 - 1) :=
  ⟨36, by norm_num, by norm_num⟩
private theorem exists_698 (hs : ¬ (2 < 698 ∧ IsSquare 698)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (698 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_699 (hs : ¬ (2 < 699 ∧ IsSquare 699)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (699 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_700 (hs : ¬ (2 < 700 ∧ IsSquare 700)) : ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (700 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_block_551_570 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 570) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_551 hs
  · exact exists_552 hs
  · exact exists_553 hs
  · exact exists_554 hs
  · exact exists_555 hs
  · exact exists_556 hs
  · exact exists_557 hs
  · exact exists_558 hs
  · exact exists_559 hs
  · exact exists_560 hs
  · exact exists_561 hs
  · exact exists_562 hs
  · exact exists_563 hs
  · exact exists_564 hs
  · exact exists_565 hs
  · exact exists_566 hs
  · exact exists_567 hs
  · exact exists_568 hs
  · exact exists_569 hs
  · exact exists_570 hs
private theorem exists_block_571_590 (k : ℕ) (hlo : 571 ≤ k) (hhi : k ≤ 590) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_571 hs
  · exact exists_572 hs
  · exact exists_573 hs
  · exact exists_574 hs
  · exact exists_575 hs
  · exact exists_576 hs
  · exact exists_577 hs
  · exact exists_578 hs
  · exact exists_579 hs
  · exact exists_580 hs
  · exact exists_581 hs
  · exact exists_582 hs
  · exact exists_583 hs
  · exact exists_584 hs
  · exact exists_585 hs
  · exact exists_586 hs
  · exact exists_587 hs
  · exact exists_588 hs
  · exact exists_589 hs
  · exact exists_590 hs
private theorem exists_block_591_610 (k : ℕ) (hlo : 591 ≤ k) (hhi : k ≤ 610) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_591 hs
  · exact exists_592 hs
  · exact exists_593 hs
  · exact exists_594 hs
  · exact exists_595 hs
  · exact exists_596 hs
  · exact exists_597 hs
  · exact exists_598 hs
  · exact exists_599 hs
  · exact exists_600 hs
  · exact exists_601 hs
  · exact exists_602 hs
  · exact exists_603 hs
  · exact exists_604 hs
  · exact exists_605 hs
  · exact exists_606 hs
  · exact exists_607 hs
  · exact exists_608 hs
  · exact exists_609 hs
  · exact exists_610 hs
private theorem exists_block_611_630 (k : ℕ) (hlo : 611 ≤ k) (hhi : k ≤ 630) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_611 hs
  · exact exists_612 hs
  · exact exists_613 hs
  · exact exists_614 hs
  · exact exists_615 hs
  · exact exists_616 hs
  · exact exists_617 hs
  · exact exists_618 hs
  · exact exists_619 hs
  · exact exists_620 hs
  · exact exists_621 hs
  · exact exists_622 hs
  · exact exists_623 hs
  · exact exists_624 hs
  · exact exists_625 hs
  · exact exists_626 hs
  · exact exists_627 hs
  · exact exists_628 hs
  · exact exists_629 hs
  · exact exists_630 hs
private theorem exists_block_631_650 (k : ℕ) (hlo : 631 ≤ k) (hhi : k ≤ 650) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_631 hs
  · exact exists_632 hs
  · exact exists_633 hs
  · exact exists_634 hs
  · exact exists_635 hs
  · exact exists_636 hs
  · exact exists_637 hs
  · exact exists_638 hs
  · exact exists_639 hs
  · exact exists_640 hs
  · exact exists_641 hs
  · exact exists_642 hs
  · exact exists_643 hs
  · exact exists_644 hs
  · exact exists_645 hs
  · exact exists_646 hs
  · exact exists_647 hs
  · exact exists_648 hs
  · exact exists_649 hs
  · exact exists_650 hs
private theorem exists_block_651_670 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 670) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_651 hs
  · exact exists_652 hs
  · exact exists_653 hs
  · exact exists_654 hs
  · exact exists_655 hs
  · exact exists_656 hs
  · exact exists_657 hs
  · exact exists_658 hs
  · exact exists_659 hs
  · exact exists_660 hs
  · exact exists_661 hs
  · exact exists_662 hs
  · exact exists_663 hs
  · exact exists_664 hs
  · exact exists_665 hs
  · exact exists_666 hs
  · exact exists_667 hs
  · exact exists_668 hs
  · exact exists_669 hs
  · exact exists_670 hs
private theorem exists_block_671_690 (k : ℕ) (hlo : 671 ≤ k) (hhi : k ≤ 690) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_671 hs
  · exact exists_672 hs
  · exact exists_673 hs
  · exact exists_674 hs
  · exact exists_675 hs
  · exact exists_676 hs
  · exact exists_677 hs
  · exact exists_678 hs
  · exact exists_679 hs
  · exact exists_680 hs
  · exact exists_681 hs
  · exact exists_682 hs
  · exact exists_683 hs
  · exact exists_684 hs
  · exact exists_685 hs
  · exact exists_686 hs
  · exact exists_687 hs
  · exact exists_688 hs
  · exact exists_689 hs
  · exact exists_690 hs
private theorem exists_block_691_700 (k : ℕ) (hlo : 691 ≤ k) (hhi : k ≤ 700) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  interval_cases k
  · exact exists_691 hs
  · exact exists_692 hs
  · exact exists_693 hs
  · exact exists_694 hs
  · exact exists_695 hs
  · exact exists_696 hs
  · exact exists_697 hs
  · exact exists_698 hs
  · exact exists_699 hs
  · exact exists_700 hs

private theorem exists_of_range (k : ℕ) (hn : 550 < k) (hN : k ≤ 700) (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  rcases Nat.lt_or_ge k 571 with h571 | h571
  · exact exists_block_551_570 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h571) hs
  rcases Nat.lt_or_ge k 591 with h591 | h591
  · exact exists_block_571_590 k h571 (Nat.lt_succ_iff.mp h591) hs
  rcases Nat.lt_or_ge k 611 with h611 | h611
  · exact exists_block_591_610 k h591 (Nat.lt_succ_iff.mp h611) hs
  rcases Nat.lt_or_ge k 631 with h631 | h631
  · exact exists_block_611_630 k h611 (Nat.lt_succ_iff.mp h631) hs
  rcases Nat.lt_or_ge k 651 with h651 | h651
  · exact exists_block_631_650 k h631 (Nat.lt_succ_iff.mp h651) hs
  rcases Nat.lt_or_ge k 671 with h671 | h671
  · exact exists_block_651_670 k h651 (Nat.lt_succ_iff.mp h671) hs
  rcases Nat.lt_or_ge k 691 with h691 | h691
  · exact exists_block_671_690 k h671 (Nat.lt_succ_iff.mp h691) hs
  exact exists_block_691_700 k h691 hN hs

def H1 : Prop :=
  ∀ k : ℕ, 550 < k → k ≤ 700 → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

def H2 : Prop :=
  ∀ k : ℕ, 700 < k → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) → ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

theorem H1_holds : H1 := by
  intro k hn hN hs
  exact exists_of_range k hn hN hs

theorem main : H1 → H2 → OMA.R_oeis_a090688_R1_H2_R1.H2 := by
  intro h1 h2 k hl hx0 hs
  rcases Nat.lt_or_ge 700 k with h | h
  · exact h2 k h hx0 hs
  · exact h1 k hl h hs

end OMA.R_oeis_a090688_R1_H2_R1_H2_R1
