import OMAReductions.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-
  Every m with 550 < m ≤ 700 satisfies the leftover claim of oeis-a171751.R1.H2.R2.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (400 < m ≤ 550).
  The leftover is every m > 700.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1

private theorem exists_551 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 551 ∧ ((4 * 551) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 552 ∧ ((4 * 552) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 553 ∧ ((4 * 553) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 554 ∧ ((4 * 554) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 555 ∧ ((4 * 555) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 556 ∧ ((4 * 556) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 557 ∧ ((4 * 557) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 558 ∧ ((4 * 558) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 559 ∧ ((4 * 559) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 560 ∧ ((4 * 560) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 561 ∧ ((4 * 561) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 562 ∧ ((4 * 562) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 563 ∧ ((4 * 563) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 564 ∧ ((4 * 564) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 565 ∧ ((4 * 565) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 566 ∧ ((4 * 566) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 567 ∧ ((4 * 567) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 568 ∧ ((4 * 568) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 569 ∧ ((4 * 569) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 570 ∧ ((4 * 570) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 571 ∧ ((4 * 571) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 572 ∧ ((4 * 572) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 573 ∧ ((4 * 573) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 574 ∧ ((4 * 574) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 575 ∧ ((4 * 575) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 576 ∧ ((4 * 576) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 577 ∧ ((4 * 577) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 578 ∧ ((4 * 578) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 579 ∧ ((4 * 579) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 580 ∧ ((4 * 580) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 581 ∧ ((4 * 581) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 582 ∧ ((4 * 582) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 583 ∧ ((4 * 583) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 584 ∧ ((4 * 584) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 585 ∧ ((4 * 585) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 586 ∧ ((4 * 586) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 587 ∧ ((4 * 587) * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 588 ∧ ((4 * 588) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 589 ∧ ((4 * 589) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 590 ∧ ((4 * 590) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 591 ∧ ((4 * 591) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 592 ∧ ((4 * 592) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 593 ∧ ((4 * 593) * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 594 ∧ ((4 * 594) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 595 ∧ ((4 * 595) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 596 ∧ ((4 * 596) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 597 ∧ ((4 * 597) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 598 ∧ ((4 * 598) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 599 ∧ ((4 * 599) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 600 ∧ ((4 * 600) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 601 ∧ ((4 * 601) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 602 ∧ ((4 * 602) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 603 ∧ ((4 * 603) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 604 ∧ ((4 * 604) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 605 ∧ ((4 * 605) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 606 ∧ ((4 * 606) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 607 ∧ ((4 * 607) * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 608 ∧ ((4 * 608) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 609 ∧ ((4 * 609) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 610 ∧ ((4 * 610) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 611 ∧ ((4 * 611) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 612 ∧ ((4 * 612) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 613 ∧ ((4 * 613) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 614 ∧ ((4 * 614) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 615 ∧ ((4 * 615) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 616 ∧ ((4 * 616) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 617 ∧ ((4 * 617) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 618 ∧ ((4 * 618) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 619 ∧ ((4 * 619) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 620 ∧ ((4 * 620) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 621 ∧ ((4 * 621) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 622 ∧ ((4 * 622) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 623 ∧ ((4 * 623) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 624 ∧ ((4 * 624) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 625 ∧ ((4 * 625) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 626 ∧ ((4 * 626) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 627 ∧ ((4 * 627) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 628 ∧ ((4 * 628) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 629 ∧ ((4 * 629) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 630 ∧ ((4 * 630) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 631 ∧ ((4 * 631) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 632 ∧ ((4 * 632) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 633 ∧ ((4 * 633) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 634 ∧ ((4 * 634) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 635 ∧ ((4 * 635) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 636 ∧ ((4 * 636) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 637 ∧ ((4 * 637) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 638 ∧ ((4 * 638) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 639 ∧ ((4 * 639) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 640 ∧ ((4 * 640) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 641 ∧ ((4 * 641) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 642 ∧ ((4 * 642) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 643 ∧ ((4 * 643) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 644 ∧ ((4 * 644) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 645 ∧ ((4 * 645) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 646 ∧ ((4 * 646) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 647 ∧ ((4 * 647) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 648 ∧ ((4 * 648) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 649 ∧ ((4 * 649) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 650 ∧ ((4 * 650) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 651 ∧ ((4 * 651) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 652 ∧ ((4 * 652) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 653 ∧ ((4 * 653) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 654 ∧ ((4 * 654) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 655 ∧ ((4 * 655) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 656 ∧ ((4 * 656) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 657 ∧ ((4 * 657) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 658 ∧ ((4 * 658) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 659 ∧ ((4 * 659) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 660 ∧ ((4 * 660) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 661 ∧ ((4 * 661) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 662 ∧ ((4 * 662) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 663 ∧ ((4 * 663) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 664 ∧ ((4 * 664) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 665 ∧ ((4 * 665) * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 666 ∧ ((4 * 666) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 667 ∧ ((4 * 667) * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 668 ∧ ((4 * 668) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 669 ∧ ((4 * 669) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 670 ∧ ((4 * 670) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 671 ∧ ((4 * 671) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 672 ∧ ((4 * 672) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 673 ∧ ((4 * 673) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 674 ∧ ((4 * 674) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 675 ∧ ((4 * 675) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 676 ∧ ((4 * 676) * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 677 ∧ ((4 * 677) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 678 ∧ ((4 * 678) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 679 ∧ ((4 * 679) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 680 ∧ ((4 * 680) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 681 ∧ ((4 * 681) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 682 ∧ ((4 * 682) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 683 ∧ ((4 * 683) * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 684 ∧ ((4 * 684) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 685 ∧ ((4 * 685) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 686 ∧ ((4 * 686) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 687 ∧ ((4 * 687) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 688 ∧ ((4 * 688) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 689 ∧ ((4 * 689) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 690 ∧ ((4 * 690) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 691 ∧ ((4 * 691) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 692 ∧ ((4 * 692) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 693 ∧ ((4 * 693) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 694 ∧ ((4 * 694) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 695 ∧ ((4 * 695) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 696 ∧ ((4 * 696) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 697 ∧ ((4 * 697) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 698 ∧ ((4 * 698) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 699 ∧ ((4 * 699) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 700 ∧ ((4 * 700) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_551_570 (m : ℕ) (hlo : 551 ≤ m) (hhi : m ≤ 570) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
private theorem exists_block_571_590 (m : ℕ) (hlo : 571 ≤ m) (hhi : m ≤ 590) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
private theorem exists_block_591_610 (m : ℕ) (hlo : 591 ≤ m) (hhi : m ≤ 610) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
private theorem exists_block_611_630 (m : ℕ) (hlo : 611 ≤ m) (hhi : m ≤ 630) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
private theorem exists_block_631_650 (m : ℕ) (hlo : 631 ≤ m) (hhi : m ≤ 650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem exists_block_651_670 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
private theorem exists_block_671_690 (m : ℕ) (hlo : 671 ≤ m) (hhi : m ≤ 690) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
private theorem exists_block_691_700 (m : ℕ) (hlo : 691 ≤ m) (hhi : m ≤ 700) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700

private theorem exists_of_range (m : ℕ) (hn : 550 < m) (hN : m ≤ 700) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  rcases Nat.lt_or_ge m 571 with h571 | h571
  · exact exists_block_551_570 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge m 591 with h591 | h591
  · exact exists_block_571_590 m h571 (Nat.lt_succ_iff.mp h591)
  rcases Nat.lt_or_ge m 611 with h611 | h611
  · exact exists_block_591_610 m h591 (Nat.lt_succ_iff.mp h611)
  rcases Nat.lt_or_ge m 631 with h631 | h631
  · exact exists_block_611_630 m h611 (Nat.lt_succ_iff.mp h631)
  rcases Nat.lt_or_ge m 651 with h651 | h651
  · exact exists_block_631_650 m h631 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge m 671 with h671 | h671
  · exact exists_block_651_670 m h651 (Nat.lt_succ_iff.mp h671)
  rcases Nat.lt_or_ge m 691 with h691 | h691
  · exact exists_block_671_690 m h671 (Nat.lt_succ_iff.mp h691)
  exact exists_block_691_700 m h691 hN

def H1 : Prop :=
  ∀ m : ℕ, 550 < m → m ≤ 700 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 700 < m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 700 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1
