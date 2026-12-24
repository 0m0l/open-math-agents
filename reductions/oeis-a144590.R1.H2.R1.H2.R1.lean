import OMAReductions.R_oeis_a144590_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1 at p = 800 (cases in [601, 800]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1

private theorem exists_601 (hp : Nat.Prime 601) (h1 : ¬ (601 - 2).Prime) (h2 : ¬ (601 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 601 :=
  by exact absurd (by norm_num : Nat.Prime 599) h1
private theorem exists_602 (hp : Nat.Prime 602) (h1 : ¬ (602 - 2).Prime) (h2 : ¬ (602 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 602 :=
  by exact absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) (h1 : ¬ (603 - 2).Prime) (h2 : ¬ (603 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 603 :=
  by exact absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) (h1 : ¬ (604 - 2).Prime) (h2 : ¬ (604 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 604 :=
  by exact absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) (h1 : ¬ (605 - 2).Prime) (h2 : ¬ (605 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 605 :=
  by exact absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) (h1 : ¬ (606 - 2).Prime) (h2 : ¬ (606 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 606 :=
  by exact absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) (h1 : ¬ (607 - 2).Prime) (h2 : ¬ (607 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 607 :=
  by exact absurd (by norm_num : Nat.Prime 601) h2
private theorem exists_608 (hp : Nat.Prime 608) (h1 : ¬ (608 - 2).Prime) (h2 : ¬ (608 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 608 :=
  by exact absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) (h1 : ¬ (609 - 2).Prime) (h2 : ¬ (609 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 609 :=
  by exact absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) (h1 : ¬ (610 - 2).Prime) (h2 : ¬ (610 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 610 :=
  by exact absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) (h1 : ¬ (611 - 2).Prime) (h2 : ¬ (611 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 611 :=
  by exact absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) (h1 : ¬ (612 - 2).Prime) (h2 : ¬ (612 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 612 :=
  by exact absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) (h1 : ¬ (613 - 2).Prime) (h2 : ¬ (613 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 613 :=
  by exact absurd (by norm_num : Nat.Prime 607) h2
private theorem exists_614 (hp : Nat.Prime 614) (h1 : ¬ (614 - 2).Prime) (h2 : ¬ (614 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 614 :=
  by exact absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) (h1 : ¬ (615 - 2).Prime) (h2 : ¬ (615 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 615 :=
  by exact absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) (h1 : ¬ (616 - 2).Prime) (h2 : ¬ (616 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 616 :=
  by exact absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) (h1 : ¬ (617 - 2).Prime) (h2 : ¬ (617 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 617 :=
  ⟨587, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) (h1 : ¬ (618 - 2).Prime) (h2 : ¬ (618 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 618 :=
  by exact absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) (h1 : ¬ (619 - 2).Prime) (h2 : ¬ (619 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 619 :=
  by exact absurd (by norm_num : Nat.Prime 617) h1
private theorem exists_620 (hp : Nat.Prime 620) (h1 : ¬ (620 - 2).Prime) (h2 : ¬ (620 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 620 :=
  by exact absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) (h1 : ¬ (621 - 2).Prime) (h2 : ¬ (621 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 621 :=
  by exact absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) (h1 : ¬ (622 - 2).Prime) (h2 : ¬ (622 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 622 :=
  by exact absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) (h1 : ¬ (623 - 2).Prime) (h2 : ¬ (623 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 623 :=
  by exact absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) (h1 : ¬ (624 - 2).Prime) (h2 : ¬ (624 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 624 :=
  by exact absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) (h1 : ¬ (625 - 2).Prime) (h2 : ¬ (625 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 625 :=
  by exact absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) (h1 : ¬ (626 - 2).Prime) (h2 : ¬ (626 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 626 :=
  by exact absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) (h1 : ¬ (627 - 2).Prime) (h2 : ¬ (627 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 627 :=
  by exact absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) (h1 : ¬ (628 - 2).Prime) (h2 : ¬ (628 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 628 :=
  by exact absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) (h1 : ¬ (629 - 2).Prime) (h2 : ¬ (629 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 629 :=
  by exact absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) (h1 : ¬ (630 - 2).Prime) (h2 : ¬ (630 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 630 :=
  by exact absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) (h1 : ¬ (631 - 2).Prime) (h2 : ¬ (631 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 631 :=
  ⟨619, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) (h1 : ¬ (632 - 2).Prime) (h2 : ¬ (632 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 632 :=
  by exact absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) (h1 : ¬ (633 - 2).Prime) (h2 : ¬ (633 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 633 :=
  by exact absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) (h1 : ¬ (634 - 2).Prime) (h2 : ¬ (634 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 634 :=
  by exact absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) (h1 : ¬ (635 - 2).Prime) (h2 : ¬ (635 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 635 :=
  by exact absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) (h1 : ¬ (636 - 2).Prime) (h2 : ¬ (636 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 636 :=
  by exact absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) (h1 : ¬ (637 - 2).Prime) (h2 : ¬ (637 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 637 :=
  by exact absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) (h1 : ¬ (638 - 2).Prime) (h2 : ¬ (638 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 638 :=
  by exact absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) (h1 : ¬ (639 - 2).Prime) (h2 : ¬ (639 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 639 :=
  by exact absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) (h1 : ¬ (640 - 2).Prime) (h2 : ¬ (640 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 640 :=
  by exact absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) (h1 : ¬ (641 - 2).Prime) (h2 : ¬ (641 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 641 :=
  ⟨599, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) (h1 : ¬ (642 - 2).Prime) (h2 : ¬ (642 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 642 :=
  by exact absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) (h1 : ¬ (643 - 2).Prime) (h2 : ¬ (643 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 643 :=
  by exact absurd (by norm_num : Nat.Prime 641) h1
private theorem exists_644 (hp : Nat.Prime 644) (h1 : ¬ (644 - 2).Prime) (h2 : ¬ (644 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 644 :=
  by exact absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) (h1 : ¬ (645 - 2).Prime) (h2 : ¬ (645 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 645 :=
  by exact absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) (h1 : ¬ (646 - 2).Prime) (h2 : ¬ (646 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 646 :=
  by exact absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) (h1 : ¬ (647 - 2).Prime) (h2 : ¬ (647 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 647 :=
  by exact absurd (by norm_num : Nat.Prime 641) h2
private theorem exists_648 (hp : Nat.Prime 648) (h1 : ¬ (648 - 2).Prime) (h2 : ¬ (648 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 648 :=
  by exact absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) (h1 : ¬ (649 - 2).Prime) (h2 : ¬ (649 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 649 :=
  by exact absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) (h1 : ¬ (650 - 2).Prime) (h2 : ¬ (650 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 650 :=
  by exact absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) (h1 : ¬ (651 - 2).Prime) (h2 : ¬ (651 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 651 :=
  by exact absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) (h1 : ¬ (652 - 2).Prime) (h2 : ¬ (652 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 652 :=
  by exact absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) (h1 : ¬ (653 - 2).Prime) (h2 : ¬ (653 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 653 :=
  by exact absurd (by norm_num : Nat.Prime 647) h2
private theorem exists_654 (hp : Nat.Prime 654) (h1 : ¬ (654 - 2).Prime) (h2 : ¬ (654 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 654 :=
  by exact absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) (h1 : ¬ (655 - 2).Prime) (h2 : ¬ (655 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 655 :=
  by exact absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) (h1 : ¬ (656 - 2).Prime) (h2 : ¬ (656 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 656 :=
  by exact absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) (h1 : ¬ (657 - 2).Prime) (h2 : ¬ (657 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 657 :=
  by exact absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) (h1 : ¬ (658 - 2).Prime) (h2 : ¬ (658 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 658 :=
  by exact absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) (h1 : ¬ (659 - 2).Prime) (h2 : ¬ (659 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 659 :=
  by exact absurd (by norm_num : Nat.Prime 653) h2
private theorem exists_660 (hp : Nat.Prime 660) (h1 : ¬ (660 - 2).Prime) (h2 : ¬ (660 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 660 :=
  by exact absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) (h1 : ¬ (661 - 2).Prime) (h2 : ¬ (661 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 661 :=
  by exact absurd (by norm_num : Nat.Prime 659) h1
private theorem exists_662 (hp : Nat.Prime 662) (h1 : ¬ (662 - 2).Prime) (h2 : ¬ (662 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 662 :=
  by exact absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) (h1 : ¬ (663 - 2).Prime) (h2 : ¬ (663 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 663 :=
  by exact absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) (h1 : ¬ (664 - 2).Prime) (h2 : ¬ (664 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 664 :=
  by exact absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) (h1 : ¬ (665 - 2).Prime) (h2 : ¬ (665 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 665 :=
  by exact absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) (h1 : ¬ (666 - 2).Prime) (h2 : ¬ (666 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 666 :=
  by exact absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) (h1 : ¬ (667 - 2).Prime) (h2 : ¬ (667 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 667 :=
  by exact absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) (h1 : ¬ (668 - 2).Prime) (h2 : ¬ (668 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 668 :=
  by exact absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) (h1 : ¬ (669 - 2).Prime) (h2 : ¬ (669 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 669 :=
  by exact absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) (h1 : ¬ (670 - 2).Prime) (h2 : ¬ (670 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 670 :=
  by exact absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) (h1 : ¬ (671 - 2).Prime) (h2 : ¬ (671 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 671 :=
  by exact absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) (h1 : ¬ (672 - 2).Prime) (h2 : ¬ (672 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 672 :=
  by exact absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) (h1 : ¬ (673 - 2).Prime) (h2 : ¬ (673 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 673 :=
  ⟨661, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hp : Nat.Prime 674) (h1 : ¬ (674 - 2).Prime) (h2 : ¬ (674 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 674 :=
  by exact absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) (h1 : ¬ (675 - 2).Prime) (h2 : ¬ (675 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 675 :=
  by exact absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) (h1 : ¬ (676 - 2).Prime) (h2 : ¬ (676 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 676 :=
  by exact absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) (h1 : ¬ (677 - 2).Prime) (h2 : ¬ (677 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 677 :=
  ⟨647, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) (h1 : ¬ (678 - 2).Prime) (h2 : ¬ (678 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 678 :=
  by exact absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) (h1 : ¬ (679 - 2).Prime) (h2 : ¬ (679 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 679 :=
  by exact absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) (h1 : ¬ (680 - 2).Prime) (h2 : ¬ (680 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 680 :=
  by exact absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) (h1 : ¬ (681 - 2).Prime) (h2 : ¬ (681 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 681 :=
  by exact absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) (h1 : ¬ (682 - 2).Prime) (h2 : ¬ (682 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 682 :=
  by exact absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) (h1 : ¬ (683 - 2).Prime) (h2 : ¬ (683 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 683 :=
  by exact absurd (by norm_num : Nat.Prime 677) h2
private theorem exists_684 (hp : Nat.Prime 684) (h1 : ¬ (684 - 2).Prime) (h2 : ¬ (684 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 684 :=
  by exact absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) (h1 : ¬ (685 - 2).Prime) (h2 : ¬ (685 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 685 :=
  by exact absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) (h1 : ¬ (686 - 2).Prime) (h2 : ¬ (686 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 686 :=
  by exact absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) (h1 : ¬ (687 - 2).Prime) (h2 : ¬ (687 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 687 :=
  by exact absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) (h1 : ¬ (688 - 2).Prime) (h2 : ¬ (688 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 688 :=
  by exact absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) (h1 : ¬ (689 - 2).Prime) (h2 : ¬ (689 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 689 :=
  by exact absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) (h1 : ¬ (690 - 2).Prime) (h2 : ¬ (690 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 690 :=
  by exact absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) (h1 : ¬ (691 - 2).Prime) (h2 : ¬ (691 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 691 :=
  ⟨661, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hp : Nat.Prime 692) (h1 : ¬ (692 - 2).Prime) (h2 : ¬ (692 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 692 :=
  by exact absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) (h1 : ¬ (693 - 2).Prime) (h2 : ¬ (693 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 693 :=
  by exact absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) (h1 : ¬ (694 - 2).Prime) (h2 : ¬ (694 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 694 :=
  by exact absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) (h1 : ¬ (695 - 2).Prime) (h2 : ¬ (695 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 695 :=
  by exact absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) (h1 : ¬ (696 - 2).Prime) (h2 : ¬ (696 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 696 :=
  by exact absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) (h1 : ¬ (697 - 2).Prime) (h2 : ¬ (697 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 697 :=
  by exact absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) (h1 : ¬ (698 - 2).Prime) (h2 : ¬ (698 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 698 :=
  by exact absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) (h1 : ¬ (699 - 2).Prime) (h2 : ¬ (699 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 699 :=
  by exact absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) (h1 : ¬ (700 - 2).Prime) (h2 : ¬ (700 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 700 :=
  by exact absurd hp (by norm_num)
private theorem exists_701 (hp : Nat.Prime 701) (h1 : ¬ (701 - 2).Prime) (h2 : ¬ (701 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 701 :=
  ⟨659, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) (h1 : ¬ (702 - 2).Prime) (h2 : ¬ (702 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 702 :=
  by exact absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) (h1 : ¬ (703 - 2).Prime) (h2 : ¬ (703 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 703 :=
  by exact absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) (h1 : ¬ (704 - 2).Prime) (h2 : ¬ (704 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 704 :=
  by exact absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) (h1 : ¬ (705 - 2).Prime) (h2 : ¬ (705 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 705 :=
  by exact absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) (h1 : ¬ (706 - 2).Prime) (h2 : ¬ (706 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 706 :=
  by exact absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) (h1 : ¬ (707 - 2).Prime) (h2 : ¬ (707 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 707 :=
  by exact absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) (h1 : ¬ (708 - 2).Prime) (h2 : ¬ (708 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 708 :=
  by exact absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) (h1 : ¬ (709 - 2).Prime) (h2 : ¬ (709 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 709 :=
  ⟨653, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) (h1 : ¬ (710 - 2).Prime) (h2 : ¬ (710 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 710 :=
  by exact absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) (h1 : ¬ (711 - 2).Prime) (h2 : ¬ (711 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 711 :=
  by exact absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) (h1 : ¬ (712 - 2).Prime) (h2 : ¬ (712 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 712 :=
  by exact absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) (h1 : ¬ (713 - 2).Prime) (h2 : ¬ (713 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 713 :=
  by exact absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) (h1 : ¬ (714 - 2).Prime) (h2 : ¬ (714 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 714 :=
  by exact absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) (h1 : ¬ (715 - 2).Prime) (h2 : ¬ (715 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 715 :=
  by exact absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) (h1 : ¬ (716 - 2).Prime) (h2 : ¬ (716 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 716 :=
  by exact absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) (h1 : ¬ (717 - 2).Prime) (h2 : ¬ (717 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 717 :=
  by exact absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) (h1 : ¬ (718 - 2).Prime) (h2 : ¬ (718 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 718 :=
  by exact absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) (h1 : ¬ (719 - 2).Prime) (h2 : ¬ (719 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 719 :=
  ⟨677, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) (h1 : ¬ (720 - 2).Prime) (h2 : ¬ (720 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 720 :=
  by exact absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) (h1 : ¬ (721 - 2).Prime) (h2 : ¬ (721 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 721 :=
  by exact absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) (h1 : ¬ (722 - 2).Prime) (h2 : ¬ (722 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 722 :=
  by exact absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) (h1 : ¬ (723 - 2).Prime) (h2 : ¬ (723 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 723 :=
  by exact absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) (h1 : ¬ (724 - 2).Prime) (h2 : ¬ (724 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 724 :=
  by exact absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) (h1 : ¬ (725 - 2).Prime) (h2 : ¬ (725 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 725 :=
  by exact absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) (h1 : ¬ (726 - 2).Prime) (h2 : ¬ (726 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 726 :=
  by exact absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) (h1 : ¬ (727 - 2).Prime) (h2 : ¬ (727 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 727 :=
  ⟨617, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hp : Nat.Prime 728) (h1 : ¬ (728 - 2).Prime) (h2 : ¬ (728 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 728 :=
  by exact absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) (h1 : ¬ (729 - 2).Prime) (h2 : ¬ (729 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 729 :=
  by exact absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) (h1 : ¬ (730 - 2).Prime) (h2 : ¬ (730 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 730 :=
  by exact absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) (h1 : ¬ (731 - 2).Prime) (h2 : ¬ (731 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 731 :=
  by exact absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) (h1 : ¬ (732 - 2).Prime) (h2 : ¬ (732 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 732 :=
  by exact absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) (h1 : ¬ (733 - 2).Prime) (h2 : ¬ (733 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 733 :=
  by exact absurd (by norm_num : Nat.Prime 727) h2
private theorem exists_734 (hp : Nat.Prime 734) (h1 : ¬ (734 - 2).Prime) (h2 : ¬ (734 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 734 :=
  by exact absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) (h1 : ¬ (735 - 2).Prime) (h2 : ¬ (735 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 735 :=
  by exact absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) (h1 : ¬ (736 - 2).Prime) (h2 : ¬ (736 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 736 :=
  by exact absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) (h1 : ¬ (737 - 2).Prime) (h2 : ¬ (737 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 737 :=
  by exact absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) (h1 : ¬ (738 - 2).Prime) (h2 : ¬ (738 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 738 :=
  by exact absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) (h1 : ¬ (739 - 2).Prime) (h2 : ¬ (739 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 739 :=
  by exact absurd (by norm_num : Nat.Prime 733) h2
private theorem exists_740 (hp : Nat.Prime 740) (h1 : ¬ (740 - 2).Prime) (h2 : ¬ (740 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 740 :=
  by exact absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) (h1 : ¬ (741 - 2).Prime) (h2 : ¬ (741 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 741 :=
  by exact absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) (h1 : ¬ (742 - 2).Prime) (h2 : ¬ (742 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 742 :=
  by exact absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) (h1 : ¬ (743 - 2).Prime) (h2 : ¬ (743 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 743 :=
  ⟨701, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) (h1 : ¬ (744 - 2).Prime) (h2 : ¬ (744 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 744 :=
  by exact absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) (h1 : ¬ (745 - 2).Prime) (h2 : ¬ (745 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 745 :=
  by exact absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) (h1 : ¬ (746 - 2).Prime) (h2 : ¬ (746 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 746 :=
  by exact absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) (h1 : ¬ (747 - 2).Prime) (h2 : ¬ (747 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 747 :=
  by exact absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) (h1 : ¬ (748 - 2).Prime) (h2 : ¬ (748 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 748 :=
  by exact absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) (h1 : ¬ (749 - 2).Prime) (h2 : ¬ (749 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 749 :=
  by exact absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) (h1 : ¬ (750 - 2).Prime) (h2 : ¬ (750 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 750 :=
  by exact absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) (h1 : ¬ (751 - 2).Prime) (h2 : ¬ (751 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 751 :=
  ⟨739, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hp : Nat.Prime 752) (h1 : ¬ (752 - 2).Prime) (h2 : ¬ (752 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 752 :=
  by exact absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) (h1 : ¬ (753 - 2).Prime) (h2 : ¬ (753 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 753 :=
  by exact absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) (h1 : ¬ (754 - 2).Prime) (h2 : ¬ (754 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 754 :=
  by exact absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) (h1 : ¬ (755 - 2).Prime) (h2 : ¬ (755 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 755 :=
  by exact absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) (h1 : ¬ (756 - 2).Prime) (h2 : ¬ (756 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 756 :=
  by exact absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) (h1 : ¬ (757 - 2).Prime) (h2 : ¬ (757 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 757 :=
  by exact absurd (by norm_num : Nat.Prime 751) h2
private theorem exists_758 (hp : Nat.Prime 758) (h1 : ¬ (758 - 2).Prime) (h2 : ¬ (758 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 758 :=
  by exact absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) (h1 : ¬ (759 - 2).Prime) (h2 : ¬ (759 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 759 :=
  by exact absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) (h1 : ¬ (760 - 2).Prime) (h2 : ¬ (760 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 760 :=
  by exact absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) (h1 : ¬ (761 - 2).Prime) (h2 : ¬ (761 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 761 :=
  ⟨719, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hp : Nat.Prime 762) (h1 : ¬ (762 - 2).Prime) (h2 : ¬ (762 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 762 :=
  by exact absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) (h1 : ¬ (763 - 2).Prime) (h2 : ¬ (763 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 763 :=
  by exact absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) (h1 : ¬ (764 - 2).Prime) (h2 : ¬ (764 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 764 :=
  by exact absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) (h1 : ¬ (765 - 2).Prime) (h2 : ¬ (765 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 765 :=
  by exact absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) (h1 : ¬ (766 - 2).Prime) (h2 : ¬ (766 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 766 :=
  by exact absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) (h1 : ¬ (767 - 2).Prime) (h2 : ¬ (767 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 767 :=
  by exact absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) (h1 : ¬ (768 - 2).Prime) (h2 : ¬ (768 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 768 :=
  by exact absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) (h1 : ¬ (769 - 2).Prime) (h2 : ¬ (769 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 769 :=
  ⟨757, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hp : Nat.Prime 770) (h1 : ¬ (770 - 2).Prime) (h2 : ¬ (770 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 770 :=
  by exact absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) (h1 : ¬ (771 - 2).Prime) (h2 : ¬ (771 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 771 :=
  by exact absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) (h1 : ¬ (772 - 2).Prime) (h2 : ¬ (772 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 772 :=
  by exact absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) (h1 : ¬ (773 - 2).Prime) (h2 : ¬ (773 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 773 :=
  ⟨761, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hp : Nat.Prime 774) (h1 : ¬ (774 - 2).Prime) (h2 : ¬ (774 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 774 :=
  by exact absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) (h1 : ¬ (775 - 2).Prime) (h2 : ¬ (775 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 775 :=
  by exact absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) (h1 : ¬ (776 - 2).Prime) (h2 : ¬ (776 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 776 :=
  by exact absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) (h1 : ¬ (777 - 2).Prime) (h2 : ¬ (777 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 777 :=
  by exact absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) (h1 : ¬ (778 - 2).Prime) (h2 : ¬ (778 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 778 :=
  by exact absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) (h1 : ¬ (779 - 2).Prime) (h2 : ¬ (779 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 779 :=
  by exact absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) (h1 : ¬ (780 - 2).Prime) (h2 : ¬ (780 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 780 :=
  by exact absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) (h1 : ¬ (781 - 2).Prime) (h2 : ¬ (781 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 781 :=
  by exact absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) (h1 : ¬ (782 - 2).Prime) (h2 : ¬ (782 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 782 :=
  by exact absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) (h1 : ¬ (783 - 2).Prime) (h2 : ¬ (783 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 783 :=
  by exact absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) (h1 : ¬ (784 - 2).Prime) (h2 : ¬ (784 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 784 :=
  by exact absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) (h1 : ¬ (785 - 2).Prime) (h2 : ¬ (785 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 785 :=
  by exact absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) (h1 : ¬ (786 - 2).Prime) (h2 : ¬ (786 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 786 :=
  by exact absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) (h1 : ¬ (787 - 2).Prime) (h2 : ¬ (787 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 787 :=
  ⟨757, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hp : Nat.Prime 788) (h1 : ¬ (788 - 2).Prime) (h2 : ¬ (788 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 788 :=
  by exact absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) (h1 : ¬ (789 - 2).Prime) (h2 : ¬ (789 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 789 :=
  by exact absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) (h1 : ¬ (790 - 2).Prime) (h2 : ¬ (790 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 790 :=
  by exact absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) (h1 : ¬ (791 - 2).Prime) (h2 : ¬ (791 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 791 :=
  by exact absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) (h1 : ¬ (792 - 2).Prime) (h2 : ¬ (792 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 792 :=
  by exact absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) (h1 : ¬ (793 - 2).Prime) (h2 : ¬ (793 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 793 :=
  by exact absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) (h1 : ¬ (794 - 2).Prime) (h2 : ¬ (794 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 794 :=
  by exact absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) (h1 : ¬ (795 - 2).Prime) (h2 : ¬ (795 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 795 :=
  by exact absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) (h1 : ¬ (796 - 2).Prime) (h2 : ¬ (796 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 796 :=
  by exact absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) (h1 : ¬ (797 - 2).Prime) (h2 : ¬ (797 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 797 :=
  ⟨641, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hp : Nat.Prime 798) (h1 : ¬ (798 - 2).Prime) (h2 : ¬ (798 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 798 :=
  by exact absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) (h1 : ¬ (799 - 2).Prime) (h2 : ¬ (799 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 799 :=
  by exact absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) (h1 : ¬ (800 - 2).Prime) (h2 : ¬ (800 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 800 :=
  by exact absurd hp (by norm_num)

private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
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
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2
  · exact exists_755 h0 h1 h2
  · exact exists_756 h0 h1 h2
  · exact exists_757 h0 h1 h2
  · exact exists_758 h0 h1 h2
  · exact exists_759 h0 h1 h2
  · exact exists_760 h0 h1 h2
  · exact exists_761 h0 h1 h2
  · exact exists_762 h0 h1 h2
  · exact exists_763 h0 h1 h2
  · exact exists_764 h0 h1 h2
  · exact exists_765 h0 h1 h2
  · exact exists_766 h0 h1 h2
  · exact exists_767 h0 h1 h2
  · exact exists_768 h0 h1 h2
  · exact exists_769 h0 h1 h2
  · exact exists_770 h0 h1 h2
  · exact exists_771 h0 h1 h2
  · exact exists_772 h0 h1 h2
  · exact exists_773 h0 h1 h2
  · exact exists_774 h0 h1 h2
  · exact exists_775 h0 h1 h2
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_776 h0 h1 h2
  · exact exists_777 h0 h1 h2
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
  · exact exists_780 h0 h1 h2
  · exact exists_781 h0 h1 h2
  · exact exists_782 h0 h1 h2
  · exact exists_783 h0 h1 h2
  · exact exists_784 h0 h1 h2
  · exact exists_785 h0 h1 h2
  · exact exists_786 h0 h1 h2
  · exact exists_787 h0 h1 h2
  · exact exists_788 h0 h1 h2
  · exact exists_789 h0 h1 h2
  · exact exists_790 h0 h1 h2
  · exact exists_791 h0 h1 h2
  · exact exists_792 h0 h1 h2
  · exact exists_793 h0 h1 h2
  · exact exists_794 h0 h1 h2
  · exact exists_795 h0 h1 h2
  · exact exists_796 h0 h1 h2
  · exact exists_797 h0 h1 h2
  · exact exists_798 h0 h1 h2
  · exact exists_799 h0 h1 h2
  · exact exists_800 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 601 ≤ p) (hN : p ≤ 800) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p hlo (Nat.lt_succ_iff.mp h626) h0 h1 h2
  rcases Nat.lt_or_ge p 651 with h651 | h651
  · exact block_626_650 p h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2
  rcases Nat.lt_or_ge p 676 with h676 | h676
  · exact block_651_675 p h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2
  rcases Nat.lt_or_ge p 701 with h701 | h701
  · exact block_676_700 p h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) h0 h1 h2
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) h0 h1 h2
  exact block_776_800 p h776 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 600 < p → p ≤ 800 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 800 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 601 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 800
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1
