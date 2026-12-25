import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 680 (cases in [531, 680]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_531 (hd : (¬ 5 ∣ 531)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 531 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_532 (hd : (¬ 5 ∣ 532)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 532 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_533 (hd : (¬ 5 ∣ 533)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 533 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_534 (hd : (¬ 5 ∣ 534)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 534 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_535 (hd : (¬ 5 ∣ 535)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 535 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_536 (hd : (¬ 5 ∣ 536)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 536 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_537 (hd : (¬ 5 ∣ 537)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 537 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_538 (hd : (¬ 5 ∣ 538)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 538 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_539 (hd : (¬ 5 ∣ 539)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 539 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_540 (hd : (¬ 5 ∣ 540)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 540 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_541 (hd : (¬ 5 ∣ 541)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 541 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_542 (hd : (¬ 5 ∣ 542)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 542 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_543 (hd : (¬ 5 ∣ 543)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 543 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_544 (hd : (¬ 5 ∣ 544)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 544 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_545 (hd : (¬ 5 ∣ 545)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 545 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_546 (hd : (¬ 5 ∣ 546)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 546 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_547 (hd : (¬ 5 ∣ 547)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 547 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_548 (hd : (¬ 5 ∣ 548)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 548 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_549 (hd : (¬ 5 ∣ 549)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 549 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_550 (hd : (¬ 5 ∣ 550)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 550 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_551 (hd : (¬ 5 ∣ 551)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 551 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_552 (hd : (¬ 5 ∣ 552)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 552 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_553 (hd : (¬ 5 ∣ 553)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 553 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_554 (hd : (¬ 5 ∣ 554)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 554 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_555 (hd : (¬ 5 ∣ 555)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 555 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_556 (hd : (¬ 5 ∣ 556)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 556 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_557 (hd : (¬ 5 ∣ 557)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 557 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_558 (hd : (¬ 5 ∣ 558)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 558 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_559 (hd : (¬ 5 ∣ 559)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 559 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_560 (hd : (¬ 5 ∣ 560)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 560 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_561 (hd : (¬ 5 ∣ 561)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 561 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_562 (hd : (¬ 5 ∣ 562)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 562 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_563 (hd : (¬ 5 ∣ 563)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 563 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_564 (hd : (¬ 5 ∣ 564)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 564 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_565 (hd : (¬ 5 ∣ 565)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 565 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_566 (hd : (¬ 5 ∣ 566)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 566 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_567 (hd : (¬ 5 ∣ 567)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 567 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_568 (hd : (¬ 5 ∣ 568)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 568 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_569 (hd : (¬ 5 ∣ 569)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 569 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_570 (hd : (¬ 5 ∣ 570)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 570 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_571 (hd : (¬ 5 ∣ 571)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 571 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_572 (hd : (¬ 5 ∣ 572)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 572 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_573 (hd : (¬ 5 ∣ 573)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 573 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_574 (hd : (¬ 5 ∣ 574)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 574 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_575 (hd : (¬ 5 ∣ 575)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 575 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_576 (hd : (¬ 5 ∣ 576)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 576 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_577 (hd : (¬ 5 ∣ 577)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 577 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_578 (hd : (¬ 5 ∣ 578)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 578 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_579 (hd : (¬ 5 ∣ 579)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 579 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_580 (hd : (¬ 5 ∣ 580)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 580 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_581 (hd : (¬ 5 ∣ 581)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 581 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_582 (hd : (¬ 5 ∣ 582)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 582 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_583 (hd : (¬ 5 ∣ 583)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 583 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_584 (hd : (¬ 5 ∣ 584)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 584 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_585 (hd : (¬ 5 ∣ 585)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 585 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_586 (hd : (¬ 5 ∣ 586)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 586 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_587 (hd : (¬ 5 ∣ 587)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 587 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_588 (hd : (¬ 5 ∣ 588)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 588 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_589 (hd : (¬ 5 ∣ 589)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 589 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_590 (hd : (¬ 5 ∣ 590)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 590 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_591 (hd : (¬ 5 ∣ 591)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 591 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_592 (hd : (¬ 5 ∣ 592)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 592 - q * 25).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_593 (hd : (¬ 5 ∣ 593)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 593 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_594 (hd : (¬ 5 ∣ 594)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 594 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_595 (hd : (¬ 5 ∣ 595)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 595 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_596 (hd : (¬ 5 ∣ 596)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 596 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_597 (hd : (¬ 5 ∣ 597)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 597 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_598 (hd : (¬ 5 ∣ 598)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 598 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_599 (hd : (¬ 5 ∣ 599)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 599 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_600 (hd : (¬ 5 ∣ 600)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 600 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_601 (hd : (¬ 5 ∣ 601)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 601 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_602 (hd : (¬ 5 ∣ 602)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 602 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_603 (hd : (¬ 5 ∣ 603)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 603 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_604 (hd : (¬ 5 ∣ 604)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 604 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_605 (hd : (¬ 5 ∣ 605)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 605 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_606 (hd : (¬ 5 ∣ 606)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 606 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_607 (hd : (¬ 5 ∣ 607)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 607 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_608 (hd : (¬ 5 ∣ 608)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 608 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_609 (hd : (¬ 5 ∣ 609)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 609 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_610 (hd : (¬ 5 ∣ 610)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 610 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_611 (hd : (¬ 5 ∣ 611)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 611 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_612 (hd : (¬ 5 ∣ 612)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 612 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_613 (hd : (¬ 5 ∣ 613)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 613 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_614 (hd : (¬ 5 ∣ 614)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 614 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_615 (hd : (¬ 5 ∣ 615)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 615 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_616 (hd : (¬ 5 ∣ 616)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 616 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_617 (hd : (¬ 5 ∣ 617)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 617 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_618 (hd : (¬ 5 ∣ 618)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 618 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_619 (hd : (¬ 5 ∣ 619)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 619 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_620 (hd : (¬ 5 ∣ 620)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 620 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_621 (hd : (¬ 5 ∣ 621)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 621 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_622 (hd : (¬ 5 ∣ 622)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 622 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_623 (hd : (¬ 5 ∣ 623)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 623 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_624 (hd : (¬ 5 ∣ 624)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 624 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_625 (hd : (¬ 5 ∣ 625)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 625 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_626 (hd : (¬ 5 ∣ 626)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 626 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_627 (hd : (¬ 5 ∣ 627)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 627 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_628 (hd : (¬ 5 ∣ 628)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 628 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_629 (hd : (¬ 5 ∣ 629)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 629 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_630 (hd : (¬ 5 ∣ 630)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 630 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_631 (hd : (¬ 5 ∣ 631)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 631 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_632 (hd : (¬ 5 ∣ 632)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 632 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_633 (hd : (¬ 5 ∣ 633)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 633 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_634 (hd : (¬ 5 ∣ 634)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 634 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_635 (hd : (¬ 5 ∣ 635)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 635 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_636 (hd : (¬ 5 ∣ 636)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 636 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_637 (hd : (¬ 5 ∣ 637)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 637 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_638 (hd : (¬ 5 ∣ 638)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 638 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_639 (hd : (¬ 5 ∣ 639)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 639 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_640 (hd : (¬ 5 ∣ 640)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 640 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_641 (hd : (¬ 5 ∣ 641)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 641 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_642 (hd : (¬ 5 ∣ 642)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 642 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_643 (hd : (¬ 5 ∣ 643)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 643 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_644 (hd : (¬ 5 ∣ 644)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 644 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_645 (hd : (¬ 5 ∣ 645)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 645 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_646 (hd : (¬ 5 ∣ 646)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 646 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_647 (hd : (¬ 5 ∣ 647)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 647 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_648 (hd : (¬ 5 ∣ 648)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 648 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_649 (hd : (¬ 5 ∣ 649)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 649 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_650 (hd : (¬ 5 ∣ 650)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 650 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_651 (hd : (¬ 5 ∣ 651)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 651 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_652 (hd : (¬ 5 ∣ 652)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 652 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_653 (hd : (¬ 5 ∣ 653)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 653 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_654 (hd : (¬ 5 ∣ 654)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 654 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_655 (hd : (¬ 5 ∣ 655)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 655 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_656 (hd : (¬ 5 ∣ 656)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 656 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_657 (hd : (¬ 5 ∣ 657)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 657 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_658 (hd : (¬ 5 ∣ 658)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 658 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_659 (hd : (¬ 5 ∣ 659)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 659 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_660 (hd : (¬ 5 ∣ 660)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 660 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_661 (hd : (¬ 5 ∣ 661)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 661 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_662 (hd : (¬ 5 ∣ 662)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 662 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_663 (hd : (¬ 5 ∣ 663)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 663 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_664 (hd : (¬ 5 ∣ 664)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 664 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_665 (hd : (¬ 5 ∣ 665)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 665 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_666 (hd : (¬ 5 ∣ 666)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 666 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_667 (hd : (¬ 5 ∣ 667)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 667 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_668 (hd : (¬ 5 ∣ 668)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 668 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_669 (hd : (¬ 5 ∣ 669)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 669 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_670 (hd : (¬ 5 ∣ 670)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 670 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_671 (hd : (¬ 5 ∣ 671)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 671 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_672 (hd : (¬ 5 ∣ 672)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 672 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_673 (hd : (¬ 5 ∣ 673)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 673 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_674 (hd : (¬ 5 ∣ 674)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 674 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_675 (hd : (¬ 5 ∣ 675)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 675 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_676 (hd : (¬ 5 ∣ 676)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 676 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_677 (hd : (¬ 5 ∣ 677)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 677 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_678 (hd : (¬ 5 ∣ 678)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 678 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_679 (hd : (¬ 5 ∣ 679)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 679 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_680 (hd : (¬ 5 ∣ 680)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 680 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_531_555 (m : ℕ) (hlo : 531 ≤ m) (hhi : m ≤ 555) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_556_580 (m : ℕ) (hlo : 556 ≤ m) (hhi : m ≤ 580) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_581_605 (m : ℕ) (hlo : 581 ≤ m) (hhi : m ≤ 605) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_606_630 (m : ℕ) (hlo : 606 ≤ m) (hhi : m ≤ 630) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_631_655 (m : ℕ) (hlo : 631 ≤ m) (hhi : m ≤ 655) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_656_680 (m : ℕ) (hlo : 656 ≤ m) (hhi : m ≤ 680) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0

private theorem of_range (m : ℕ) (hlo : 531 ≤ m) (hN : m ≤ 680) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 556 with h556 | h556
  · exact block_531_555 m hlo (Nat.lt_succ_iff.mp h556) h0
  rcases Nat.lt_or_ge m 581 with h581 | h581
  · exact block_556_580 m h556 (Nat.lt_succ_iff.mp h581) h0
  rcases Nat.lt_or_ge m 606 with h606 | h606
  · exact block_581_605 m h581 (Nat.lt_succ_iff.mp h606) h0
  rcases Nat.lt_or_ge m 631 with h631 | h631
  · exact block_606_630 m h606 (Nat.lt_succ_iff.mp h631) h0
  rcases Nat.lt_or_ge m 656 with h656 | h656
  · exact block_631_655 m h631 (Nat.lt_succ_iff.mp h656) h0
  exact block_656_680 m h656 hN h0

def H1 : Prop := ∀ m : ℕ, 530 < m → m ≤ 680 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 680 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 531 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 680
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
