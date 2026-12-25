import OMAReductions.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_601 (ho : Odd 601) : ∃ a b c d e : ℕ, 601 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 4, 14, by norm_num [tet]⟩
private theorem exists_602 (ho : Odd 602) : ∃ a b c d e : ℕ, 602 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_603 (ho : Odd 603) : ∃ a b c d e : ℕ, 603 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 5, 14, by norm_num [tet]⟩
private theorem exists_604 (ho : Odd 604) : ∃ a b c d e : ℕ, 604 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_605 (ho : Odd 605) : ∃ a b c d e : ℕ, 605 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 5, 14, by norm_num [tet]⟩
private theorem exists_606 (ho : Odd 606) : ∃ a b c d e : ℕ, 606 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_607 (ho : Odd 607) : ∃ a b c d e : ℕ, 607 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 11, 11, by norm_num [tet]⟩
private theorem exists_608 (ho : Odd 608) : ∃ a b c d e : ℕ, 608 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_609 (ho : Odd 609) : ∃ a b c d e : ℕ, 609 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 5, 14, by norm_num [tet]⟩
private theorem exists_610 (ho : Odd 610) : ∃ a b c d e : ℕ, 610 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_611 (ho : Odd 611) : ∃ a b c d e : ℕ, 611 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 8, 13, by norm_num [tet]⟩
private theorem exists_612 (ho : Odd 612) : ∃ a b c d e : ℕ, 612 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_613 (ho : Odd 613) : ∃ a b c d e : ℕ, 613 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 9, 12, by norm_num [tet]⟩
private theorem exists_614 (ho : Odd 614) : ∃ a b c d e : ℕ, 614 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_615 (ho : Odd 615) : ∃ a b c d e : ℕ, 615 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 5, 14, by norm_num [tet]⟩
private theorem exists_616 (ho : Odd 616) : ∃ a b c d e : ℕ, 616 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_617 (ho : Odd 617) : ∃ a b c d e : ℕ, 617 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 14, by norm_num [tet]⟩
private theorem exists_618 (ho : Odd 618) : ∃ a b c d e : ℕ, 618 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_619 (ho : Odd 619) : ∃ a b c d e : ℕ, 619 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 10, 12, by norm_num [tet]⟩
private theorem exists_620 (ho : Odd 620) : ∃ a b c d e : ℕ, 620 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_621 (ho : Odd 621) : ∃ a b c d e : ℕ, 621 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 13, by norm_num [tet]⟩
private theorem exists_622 (ho : Odd 622) : ∃ a b c d e : ℕ, 622 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_623 (ho : Odd 623) : ∃ a b c d e : ℕ, 623 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 7, 13, by norm_num [tet]⟩
private theorem exists_624 (ho : Odd 624) : ∃ a b c d e : ℕ, 624 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_625 (ho : Odd 625) : ∃ a b c d e : ℕ, 625 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 9, 13, by norm_num [tet]⟩
private theorem exists_626 (ho : Odd 626) : ∃ a b c d e : ℕ, 626 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_627 (ho : Odd 627) : ∃ a b c d e : ℕ, 627 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 14, by norm_num [tet]⟩
private theorem exists_628 (ho : Odd 628) : ∃ a b c d e : ℕ, 628 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_629 (ho : Odd 629) : ∃ a b c d e : ℕ, 629 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 11, 11, by norm_num [tet]⟩
private theorem exists_630 (ho : Odd 630) : ∃ a b c d e : ℕ, 630 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_631 (ho : Odd 631) : ∃ a b c d e : ℕ, 631 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 8, 13, by norm_num [tet]⟩
private theorem exists_632 (ho : Odd 632) : ∃ a b c d e : ℕ, 632 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_633 (ho : Odd 633) : ∃ a b c d e : ℕ, 633 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 7, 7, 13, by norm_num [tet]⟩
private theorem exists_634 (ho : Odd 634) : ∃ a b c d e : ℕ, 634 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_635 (ho : Odd 635) : ∃ a b c d e : ℕ, 635 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 8, 13, by norm_num [tet]⟩
private theorem exists_636 (ho : Odd 636) : ∃ a b c d e : ℕ, 636 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_637 (ho : Odd 637) : ∃ a b c d e : ℕ, 637 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 6, 14, by norm_num [tet]⟩
private theorem exists_638 (ho : Odd 638) : ∃ a b c d e : ℕ, 638 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_639 (ho : Odd 639) : ∃ a b c d e : ℕ, 639 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 10, 12, by norm_num [tet]⟩
private theorem exists_640 (ho : Odd 640) : ∃ a b c d e : ℕ, 640 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_641 (ho : Odd 641) : ∃ a b c d e : ℕ, 641 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 9, 13, by norm_num [tet]⟩
private theorem exists_642 (ho : Odd 642) : ∃ a b c d e : ℕ, 642 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_643 (ho : Odd 643) : ∃ a b c d e : ℕ, 643 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 7, 13, by norm_num [tet]⟩
private theorem exists_644 (ho : Odd 644) : ∃ a b c d e : ℕ, 644 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_645 (ho : Odd 645) : ∃ a b c d e : ℕ, 645 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 14, by norm_num [tet]⟩
private theorem exists_646 (ho : Odd 646) : ∃ a b c d e : ℕ, 646 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_647 (ho : Odd 647) : ∃ a b c d e : ℕ, 647 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 1, 7, 14, by norm_num [tet]⟩
private theorem exists_648 (ho : Odd 648) : ∃ a b c d e : ℕ, 648 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_649 (ho : Odd 649) : ∃ a b c d e : ℕ, 649 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 9, 12, by norm_num [tet]⟩
private theorem exists_650 (ho : Odd 650) : ∃ a b c d e : ℕ, 650 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_651 (ho : Odd 651) : ∃ a b c d e : ℕ, 651 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 11, 12, by norm_num [tet]⟩
private theorem exists_652 (ho : Odd 652) : ∃ a b c d e : ℕ, 652 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_653 (ho : Odd 653) : ∃ a b c d e : ℕ, 653 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 8, 9, 12, by norm_num [tet]⟩
private theorem exists_654 (ho : Odd 654) : ∃ a b c d e : ℕ, 654 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_655 (ho : Odd 655) : ∃ a b c d e : ℕ, 655 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 9, 13, by norm_num [tet]⟩
private theorem exists_656 (ho : Odd 656) : ∃ a b c d e : ℕ, 656 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_657 (ho : Odd 657) : ∃ a b c d e : ℕ, 657 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 11, 11, by norm_num [tet]⟩
private theorem exists_658 (ho : Odd 658) : ∃ a b c d e : ℕ, 658 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_659 (ho : Odd 659) : ∃ a b c d e : ℕ, 659 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 8, 13, by norm_num [tet]⟩
private theorem exists_660 (ho : Odd 660) : ∃ a b c d e : ℕ, 660 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_661 (ho : Odd 661) : ∃ a b c d e : ℕ, 661 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 11, 12, by norm_num [tet]⟩
private theorem exists_662 (ho : Odd 662) : ∃ a b c d e : ℕ, 662 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_663 (ho : Odd 663) : ∃ a b c d e : ℕ, 663 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 8, 13, by norm_num [tet]⟩
private theorem exists_664 (ho : Odd 664) : ∃ a b c d e : ℕ, 664 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_665 (ho : Odd 665) : ∃ a b c d e : ℕ, 665 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 7, 14, by norm_num [tet]⟩
private theorem exists_666 (ho : Odd 666) : ∃ a b c d e : ℕ, 666 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_667 (ho : Odd 667) : ∃ a b c d e : ℕ, 667 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 3, 7, 11, 11, by norm_num [tet]⟩
private theorem exists_668 (ho : Odd 668) : ∃ a b c d e : ℕ, 668 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_669 (ho : Odd 669) : ∃ a b c d e : ℕ, 669 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 10, 12, by norm_num [tet]⟩
private theorem exists_670 (ho : Odd 670) : ∃ a b c d e : ℕ, 670 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_671 (ho : Odd 671) : ∃ a b c d e : ℕ, 671 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 10, 11, by norm_num [tet]⟩
private theorem exists_672 (ho : Odd 672) : ∃ a b c d e : ℕ, 672 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_673 (ho : Odd 673) : ∃ a b c d e : ℕ, 673 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 6, 14, by norm_num [tet]⟩
private theorem exists_674 (ho : Odd 674) : ∃ a b c d e : ℕ, 674 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_675 (ho : Odd 675) : ∃ a b c d e : ℕ, 675 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 10, 13, by norm_num [tet]⟩
private theorem exists_676 (ho : Odd 676) : ∃ a b c d e : ℕ, 676 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_677 (ho : Odd 677) : ∃ a b c d e : ℕ, 677 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 10, 13, by norm_num [tet]⟩
private theorem exists_678 (ho : Odd 678) : ∃ a b c d e : ℕ, 678 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_679 (ho : Odd 679) : ∃ a b c d e : ℕ, 679 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 10, 13, by norm_num [tet]⟩
private theorem exists_680 (ho : Odd 680) : ∃ a b c d e : ℕ, 680 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_681 (ho : Odd 681) : ∃ a b c d e : ℕ, 681 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 1, 15, by norm_num [tet]⟩
private theorem exists_682 (ho : Odd 682) : ∃ a b c d e : ℕ, 682 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_683 (ho : Odd 683) : ∃ a b c d e : ℕ, 683 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 1, 15, by norm_num [tet]⟩
private theorem exists_684 (ho : Odd 684) : ∃ a b c d e : ℕ, 684 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_685 (ho : Odd 685) : ∃ a b c d e : ℕ, 685 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 2, 15, by norm_num [tet]⟩
private theorem exists_686 (ho : Odd 686) : ∃ a b c d e : ℕ, 686 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_687 (ho : Odd 687) : ∃ a b c d e : ℕ, 687 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 6, 8, 13, by norm_num [tet]⟩
private theorem exists_688 (ho : Odd 688) : ∃ a b c d e : ℕ, 688 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_689 (ho : Odd 689) : ∃ a b c d e : ℕ, 689 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 2, 15, by norm_num [tet]⟩
private theorem exists_690 (ho : Odd 690) : ∃ a b c d e : ℕ, 690 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_691 (ho : Odd 691) : ∃ a b c d e : ℕ, 691 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 3, 15, by norm_num [tet]⟩
private theorem exists_692 (ho : Odd 692) : ∃ a b c d e : ℕ, 692 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_693 (ho : Odd 693) : ∃ a b c d e : ℕ, 693 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 8, 11, 11, by norm_num [tet]⟩
private theorem exists_694 (ho : Odd 694) : ∃ a b c d e : ℕ, 694 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_695 (ho : Odd 695) : ∃ a b c d e : ℕ, 695 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 10, 13, by norm_num [tet]⟩
private theorem exists_696 (ho : Odd 696) : ∃ a b c d e : ℕ, 696 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_697 (ho : Odd 697) : ∃ a b c d e : ℕ, 697 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 7, 7, 9, 12, by norm_num [tet]⟩
private theorem exists_698 (ho : Odd 698) : ∃ a b c d e : ℕ, 698 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_699 (ho : Odd 699) : ∃ a b c d e : ℕ, 699 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 10, 13, by norm_num [tet]⟩
private theorem exists_700 (ho : Odd 700) : ∃ a b c d e : ℕ, 700 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_701 (ho : Odd 701) : ∃ a b c d e : ℕ, 701 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 4, 15, by norm_num [tet]⟩
private theorem exists_702 (ho : Odd 702) : ∃ a b c d e : ℕ, 702 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_703 (ho : Odd 703) : ∃ a b c d e : ℕ, 703 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 7, 10, 12, by norm_num [tet]⟩
private theorem exists_704 (ho : Odd 704) : ∃ a b c d e : ℕ, 704 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_705 (ho : Odd 705) : ∃ a b c d e : ℕ, 705 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 4, 15, by norm_num [tet]⟩
private theorem exists_706 (ho : Odd 706) : ∃ a b c d e : ℕ, 706 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_707 (ho : Odd 707) : ∃ a b c d e : ℕ, 707 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 11, 12, by norm_num [tet]⟩
private theorem exists_708 (ho : Odd 708) : ∃ a b c d e : ℕ, 708 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_709 (ho : Odd 709) : ∃ a b c d e : ℕ, 709 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 2, 2, 4, 15, by norm_num [tet]⟩
private theorem exists_710 (ho : Odd 710) : ∃ a b c d e : ℕ, 710 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_711 (ho : Odd 711) : ∃ a b c d e : ℕ, 711 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 4, 15, by norm_num [tet]⟩
private theorem exists_712 (ho : Odd 712) : ∃ a b c d e : ℕ, 712 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_713 (ho : Odd 713) : ∃ a b c d e : ℕ, 713 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 4, 8, 11, 11, by norm_num [tet]⟩
private theorem exists_714 (ho : Odd 714) : ∃ a b c d e : ℕ, 714 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_715 (ho : Odd 715) : ∃ a b c d e : ℕ, 715 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 5, 15, by norm_num [tet]⟩
private theorem exists_716 (ho : Odd 716) : ∃ a b c d e : ℕ, 716 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_717 (ho : Odd 717) : ∃ a b c d e : ℕ, 717 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 5, 15, by norm_num [tet]⟩
private theorem exists_718 (ho : Odd 718) : ∃ a b c d e : ℕ, 718 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_719 (ho : Odd 719) : ∃ a b c d e : ℕ, 719 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 5, 15, by norm_num [tet]⟩
private theorem exists_720 (ho : Odd 720) : ∃ a b c d e : ℕ, 720 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_721 (ho : Odd 721) : ∃ a b c d e : ℕ, 721 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 4, 15, by norm_num [tet]⟩
private theorem exists_722 (ho : Odd 722) : ∃ a b c d e : ℕ, 722 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_723 (ho : Odd 723) : ∃ a b c d e : ℕ, 723 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 5, 15, by norm_num [tet]⟩
private theorem exists_724 (ho : Odd 724) : ∃ a b c d e : ℕ, 724 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_725 (ho : Odd 725) : ∃ a b c d e : ℕ, 725 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 14, by norm_num [tet]⟩
private theorem exists_726 (ho : Odd 726) : ∃ a b c d e : ℕ, 726 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_727 (ho : Odd 727) : ∃ a b c d e : ℕ, 727 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 9, 14, by norm_num [tet]⟩
private theorem exists_728 (ho : Odd 728) : ∃ a b c d e : ℕ, 728 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_729 (ho : Odd 729) : ∃ a b c d e : ℕ, 729 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 12, 12, by norm_num [tet]⟩
private theorem exists_730 (ho : Odd 730) : ∃ a b c d e : ℕ, 730 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_731 (ho : Odd 731) : ∃ a b c d e : ℕ, 731 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 10, 13, by norm_num [tet]⟩
private theorem exists_732 (ho : Odd 732) : ∃ a b c d e : ℕ, 732 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_733 (ho : Odd 733) : ∃ a b c d e : ℕ, 733 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 12, 12, by norm_num [tet]⟩
private theorem exists_734 (ho : Odd 734) : ∃ a b c d e : ℕ, 734 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_735 (ho : Odd 735) : ∃ a b c d e : ℕ, 735 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 9, 14, by norm_num [tet]⟩
private theorem exists_736 (ho : Odd 736) : ∃ a b c d e : ℕ, 736 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_737 (ho : Odd 737) : ∃ a b c d e : ℕ, 737 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 15, by norm_num [tet]⟩
private theorem exists_738 (ho : Odd 738) : ∃ a b c d e : ℕ, 738 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_739 (ho : Odd 739) : ∃ a b c d e : ℕ, 739 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 12, 12, by norm_num [tet]⟩
private theorem exists_740 (ho : Odd 740) : ∃ a b c d e : ℕ, 740 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_741 (ho : Odd 741) : ∃ a b c d e : ℕ, 741 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 11, 13, by norm_num [tet]⟩
private theorem exists_742 (ho : Odd 742) : ∃ a b c d e : ℕ, 742 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_743 (ho : Odd 743) : ∃ a b c d e : ℕ, 743 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 11, 13, by norm_num [tet]⟩
private theorem exists_744 (ho : Odd 744) : ∃ a b c d e : ℕ, 744 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_745 (ho : Odd 745) : ∃ a b c d e : ℕ, 745 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 11, 13, by norm_num [tet]⟩
private theorem exists_746 (ho : Odd 746) : ∃ a b c d e : ℕ, 746 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_747 (ho : Odd 747) : ∃ a b c d e : ℕ, 747 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 15, by norm_num [tet]⟩
private theorem exists_748 (ho : Odd 748) : ∃ a b c d e : ℕ, 748 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_749 (ho : Odd 749) : ∃ a b c d e : ℕ, 749 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 10, 12, by norm_num [tet]⟩
private theorem exists_750 (ho : Odd 750) : ∃ a b c d e : ℕ, 750 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 750 < n → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1
