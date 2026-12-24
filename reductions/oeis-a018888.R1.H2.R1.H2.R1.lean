import OMAReductions.R_oeis_a018888_R1_H2_R1
import Mathlib

/-
  Next 150 values of the leftover of oeis-a018888.R1.H2.R1.
-/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888
private theorem exists_605 (h8 : ¬ 8 ∣ 605) : SumSevenCubes 605 :=
  ⟨![6, 5, 4, 4, 4, 4, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_606 (h8 : ¬ 8 ∣ 606) : SumSevenCubes 606 :=
  ⟨![7, 5, 4, 4, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_607 (h8 : ¬ 8 ∣ 607) : SumSevenCubes 607 :=
  ⟨![6, 5, 5, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_608 (h8 : ¬ 8 ∣ 608) : SumSevenCubes 608 :=
  absurd (by norm_num) h8
private theorem exists_609 (h8 : ¬ 8 ∣ 609) : SumSevenCubes 609 :=
  ⟨![7, 5, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_610 (h8 : ¬ 8 ∣ 610) : SumSevenCubes 610 :=
  ⟨![6, 5, 5, 4, 4, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_611 (h8 : ¬ 8 ∣ 611) : SumSevenCubes 611 :=
  ⟨![6, 5, 5, 4, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_612 (h8 : ¬ 8 ∣ 612) : SumSevenCubes 612 :=
  ⟨![6, 6, 5, 3, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_613 (h8 : ¬ 8 ∣ 613) : SumSevenCubes 613 :=
  ⟨![6, 6, 5, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_614 (h8 : ¬ 8 ∣ 614) : SumSevenCubes 614 :=
  ⟨![6, 6, 4, 4, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_615 (h8 : ¬ 8 ∣ 615) : SumSevenCubes 615 :=
  ⟨![6, 5, 5, 5, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_616 (h8 : ¬ 8 ∣ 616) : SumSevenCubes 616 :=
  absurd (by norm_num) h8
private theorem exists_617 (h8 : ¬ 8 ∣ 617) : SumSevenCubes 617 :=
  ⟨![7, 5, 5, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_618 (h8 : ¬ 8 ∣ 618) : SumSevenCubes 618 :=
  ⟨![5, 5, 5, 5, 4, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_619 (h8 : ¬ 8 ∣ 619) : SumSevenCubes 619 :=
  ⟨![6, 5, 5, 5, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_620 (h8 : ¬ 8 ∣ 620) : SumSevenCubes 620 :=
  ⟨![6, 5, 5, 5, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_621 (h8 : ¬ 8 ∣ 621) : SumSevenCubes 621 :=
  ⟨![6, 5, 5, 4, 4, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_622 (h8 : ¬ 8 ∣ 622) : SumSevenCubes 622 :=
  ⟨![6, 5, 5, 4, 4, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_623 (h8 : ¬ 8 ∣ 623) : SumSevenCubes 623 :=
  ⟨![6, 6, 5, 4, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_624 (h8 : ¬ 8 ∣ 624) : SumSevenCubes 624 :=
  absurd (by norm_num) h8
private theorem exists_625 (h8 : ¬ 8 ∣ 625) : SumSevenCubes 625 :=
  ⟨![5, 5, 5, 5, 5, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_626 (h8 : ¬ 8 ∣ 626) : SumSevenCubes 626 :=
  ⟨![5, 5, 5, 5, 5, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_627 (h8 : ¬ 8 ∣ 627) : SumSevenCubes 627 :=
  ⟨![5, 5, 5, 5, 5, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_628 (h8 : ¬ 8 ∣ 628) : SumSevenCubes 628 :=
  ⟨![5, 5, 5, 5, 4, 4, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_629 (h8 : ¬ 8 ∣ 629) : SumSevenCubes 629 :=
  ⟨![5, 5, 5, 5, 4, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_630 (h8 : ¬ 8 ∣ 630) : SumSevenCubes 630 :=
  ⟨![6, 6, 5, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_631 (h8 : ¬ 8 ∣ 631) : SumSevenCubes 631 :=
  ⟨![5, 5, 5, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_632 (h8 : ¬ 8 ∣ 632) : SumSevenCubes 632 :=
  absurd (by norm_num) h8
private theorem exists_633 (h8 : ¬ 8 ∣ 633) : SumSevenCubes 633 :=
  ⟨![5, 5, 5, 5, 5, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_634 (h8 : ¬ 8 ∣ 634) : SumSevenCubes 634 :=
  ⟨![5, 5, 5, 5, 5, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_635 (h8 : ¬ 8 ∣ 635) : SumSevenCubes 635 :=
  ⟨![8, 4, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_636 (h8 : ¬ 8 ∣ 636) : SumSevenCubes 636 :=
  ⟨![5, 5, 5, 5, 4, 4, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_637 (h8 : ¬ 8 ∣ 637) : SumSevenCubes 637 :=
  ⟨![6, 6, 5, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_638 (h8 : ¬ 8 ∣ 638) : SumSevenCubes 638 :=
  ⟨![6, 6, 5, 3, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_639 (h8 : ¬ 8 ∣ 639) : SumSevenCubes 639 :=
  ⟨![6, 6, 5, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_640 (h8 : ¬ 8 ∣ 640) : SumSevenCubes 640 :=
  absurd (by norm_num) h8
private theorem exists_641 (h8 : ¬ 8 ∣ 641) : SumSevenCubes 641 :=
  ⟨![5, 5, 5, 5, 5, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_642 (h8 : ¬ 8 ∣ 642) : SumSevenCubes 642 :=
  ⟨![7, 6, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_643 (h8 : ¬ 8 ∣ 643) : SumSevenCubes 643 :=
  ⟨![8, 4, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_644 (h8 : ¬ 8 ∣ 644) : SumSevenCubes 644 :=
  ⟨![7, 5, 5, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_645 (h8 : ¬ 8 ∣ 645) : SumSevenCubes 645 :=
  ⟨![6, 5, 5, 5, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_646 (h8 : ¬ 8 ∣ 646) : SumSevenCubes 646 :=
  ⟨![6, 5, 5, 5, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_647 (h8 : ¬ 8 ∣ 647) : SumSevenCubes 647 :=
  ⟨![7, 5, 5, 3, 3, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_648 (h8 : ¬ 8 ∣ 648) : SumSevenCubes 648 :=
  absurd (by norm_num) h8
private theorem exists_649 (h8 : ¬ 8 ∣ 649) : SumSevenCubes 649 :=
  ⟨![6, 6, 5, 4, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_650 (h8 : ¬ 8 ∣ 650) : SumSevenCubes 650 :=
  ⟨![6, 6, 5, 4, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_651 (h8 : ¬ 8 ∣ 651) : SumSevenCubes 651 :=
  ⟨![6, 6, 4, 4, 4, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_652 (h8 : ¬ 8 ∣ 652) : SumSevenCubes 652 :=
  ⟨![5, 5, 5, 5, 5, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_653 (h8 : ¬ 8 ∣ 653) : SumSevenCubes 653 :=
  ⟨![5, 5, 5, 5, 5, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_654 (h8 : ¬ 8 ∣ 654) : SumSevenCubes 654 :=
  ⟨![8, 4, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_655 (h8 : ¬ 8 ∣ 655) : SumSevenCubes 655 :=
  ⟨![5, 5, 5, 5, 4, 4, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_656 (h8 : ¬ 8 ∣ 656) : SumSevenCubes 656 :=
  absurd (by norm_num) h8
private theorem exists_657 (h8 : ¬ 8 ∣ 657) : SumSevenCubes 657 :=
  ⟨![6, 5, 5, 5, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_658 (h8 : ¬ 8 ∣ 658) : SumSevenCubes 658 :=
  ⟨![6, 5, 5, 4, 4, 4, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_659 (h8 : ¬ 8 ∣ 659) : SumSevenCubes 659 :=
  ⟨![6, 5, 5, 4, 4, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_660 (h8 : ¬ 8 ∣ 660) : SumSevenCubes 660 :=
  ⟨![5, 5, 5, 5, 5, 3, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_661 (h8 : ¬ 8 ∣ 661) : SumSevenCubes 661 :=
  ⟨![6, 5, 4, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_662 (h8 : ¬ 8 ∣ 662) : SumSevenCubes 662 :=
  ⟨![7, 5, 4, 4, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_663 (h8 : ¬ 8 ∣ 663) : SumSevenCubes 663 :=
  ⟨![6, 5, 5, 5, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_664 (h8 : ¬ 8 ∣ 664) : SumSevenCubes 664 :=
  absurd (by norm_num) h8
private theorem exists_665 (h8 : ¬ 8 ∣ 665) : SumSevenCubes 665 :=
  ⟨![6, 6, 5, 3, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_666 (h8 : ¬ 8 ∣ 666) : SumSevenCubes 666 :=
  ⟨![6, 5, 5, 4, 4, 4, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_667 (h8 : ¬ 8 ∣ 667) : SumSevenCubes 667 :=
  ⟨![7, 5, 5, 4, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_668 (h8 : ¬ 8 ∣ 668) : SumSevenCubes 668 :=
  ⟨![7, 5, 4, 4, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_669 (h8 : ¬ 8 ∣ 669) : SumSevenCubes 669 :=
  ⟨![7, 5, 4, 4, 4, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_670 (h8 : ¬ 8 ∣ 670) : SumSevenCubes 670 :=
  ⟨![8, 4, 4, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_671 (h8 : ¬ 8 ∣ 671) : SumSevenCubes 671 :=
  ⟨![6, 5, 5, 5, 4, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_672 (h8 : ¬ 8 ∣ 672) : SumSevenCubes 672 :=
  absurd (by norm_num) h8
private theorem exists_673 (h8 : ¬ 8 ∣ 673) : SumSevenCubes 673 :=
  ⟨![6, 6, 6, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_674 (h8 : ¬ 8 ∣ 674) : SumSevenCubes 674 :=
  ⟨![7, 5, 5, 3, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_675 (h8 : ¬ 8 ∣ 675) : SumSevenCubes 675 :=
  ⟨![6, 6, 5, 4, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_676 (h8 : ¬ 8 ∣ 676) : SumSevenCubes 676 :=
  ⟨![6, 6, 5, 4, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_677 (h8 : ¬ 8 ∣ 677) : SumSevenCubes 677 :=
  ⟨![6, 6, 6, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_678 (h8 : ¬ 8 ∣ 678) : SumSevenCubes 678 :=
  ⟨![6, 6, 4, 4, 4, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_679 (h8 : ¬ 8 ∣ 679) : SumSevenCubes 679 :=
  ⟨![5, 5, 5, 5, 5, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_680 (h8 : ¬ 8 ∣ 680) : SumSevenCubes 680 :=
  absurd (by norm_num) h8
private theorem exists_681 (h8 : ¬ 8 ∣ 681) : SumSevenCubes 681 :=
  ⟨![7, 5, 5, 4, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_682 (h8 : ¬ 8 ∣ 682) : SumSevenCubes 682 :=
  ⟨![6, 5, 5, 5, 4, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_683 (h8 : ¬ 8 ∣ 683) : SumSevenCubes 683 :=
  ⟨![6, 5, 5, 5, 4, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_684 (h8 : ¬ 8 ∣ 684) : SumSevenCubes 684 :=
  ⟨![6, 6, 5, 5, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_685 (h8 : ¬ 8 ∣ 685) : SumSevenCubes 685 :=
  ⟨![6, 5, 5, 4, 4, 4, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_686 (h8 : ¬ 8 ∣ 686) : SumSevenCubes 686 :=
  ⟨![6, 6, 5, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_687 (h8 : ¬ 8 ∣ 687) : SumSevenCubes 687 :=
  ⟨![6, 6, 5, 4, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_688 (h8 : ¬ 8 ∣ 688) : SumSevenCubes 688 :=
  absurd (by norm_num) h8
private theorem exists_689 (h8 : ¬ 8 ∣ 689) : SumSevenCubes 689 :=
  ⟨![5, 5, 5, 5, 5, 4, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_690 (h8 : ¬ 8 ∣ 690) : SumSevenCubes 690 :=
  ⟨![5, 5, 5, 5, 5, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_691 (h8 : ¬ 8 ∣ 691) : SumSevenCubes 691 :=
  ⟨![6, 6, 5, 5, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_692 (h8 : ¬ 8 ∣ 692) : SumSevenCubes 692 :=
  ⟨![5, 5, 5, 5, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_693 (h8 : ¬ 8 ∣ 693) : SumSevenCubes 693 :=
  ⟨![6, 6, 5, 4, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_694 (h8 : ¬ 8 ∣ 694) : SumSevenCubes 694 :=
  ⟨![6, 6, 5, 4, 4, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_695 (h8 : ¬ 8 ∣ 695) : SumSevenCubes 695 :=
  ⟨![7, 5, 4, 4, 4, 3, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_696 (h8 : ¬ 8 ∣ 696) : SumSevenCubes 696 :=
  absurd (by norm_num) h8
private theorem exists_697 (h8 : ¬ 8 ∣ 697) : SumSevenCubes 697 :=
  ⟨![5, 5, 5, 5, 5, 4, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_698 (h8 : ¬ 8 ∣ 698) : SumSevenCubes 698 :=
  ⟨![6, 6, 5, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_699 (h8 : ¬ 8 ∣ 699) : SumSevenCubes 699 :=
  ⟨![6, 6, 5, 5, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_700 (h8 : ¬ 8 ∣ 700) : SumSevenCubes 700 :=
  ⟨![7, 5, 5, 4, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_701 (h8 : ¬ 8 ∣ 701) : SumSevenCubes 701 :=
  ⟨![6, 6, 5, 4, 4, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_702 (h8 : ¬ 8 ∣ 702) : SumSevenCubes 702 :=
  ⟨![6, 6, 5, 4, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_703 (h8 : ¬ 8 ∣ 703) : SumSevenCubes 703 :=
  ⟨![6, 6, 6, 3, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_704 (h8 : ¬ 8 ∣ 704) : SumSevenCubes 704 :=
  absurd (by norm_num) h8
private theorem exists_705 (h8 : ¬ 8 ∣ 705) : SumSevenCubes 705 :=
  ⟨![7, 6, 4, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_706 (h8 : ¬ 8 ∣ 706) : SumSevenCubes 706 :=
  ⟨![6, 6, 5, 5, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_707 (h8 : ¬ 8 ∣ 707) : SumSevenCubes 707 :=
  ⟨![8, 4, 4, 4, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_708 (h8 : ¬ 8 ∣ 708) : SumSevenCubes 708 :=
  ⟨![7, 6, 5, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_709 (h8 : ¬ 8 ∣ 709) : SumSevenCubes 709 :=
  ⟨![6, 5, 5, 5, 4, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_710 (h8 : ¬ 8 ∣ 710) : SumSevenCubes 710 :=
  ⟨![6, 6, 5, 5, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_711 (h8 : ¬ 8 ∣ 711) : SumSevenCubes 711 :=
  ⟨![6, 6, 5, 5, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_712 (h8 : ¬ 8 ∣ 712) : SumSevenCubes 712 :=
  absurd (by norm_num) h8
private theorem exists_713 (h8 : ¬ 8 ∣ 713) : SumSevenCubes 713 :=
  ⟨![6, 6, 5, 4, 4, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_714 (h8 : ¬ 8 ∣ 714) : SumSevenCubes 714 :=
  ⟨![6, 6, 6, 4, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_715 (h8 : ¬ 8 ∣ 715) : SumSevenCubes 715 :=
  ⟨![6, 6, 4, 4, 4, 4, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_716 (h8 : ¬ 8 ∣ 716) : SumSevenCubes 716 :=
  ⟨![5, 5, 5, 5, 5, 4, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_717 (h8 : ¬ 8 ∣ 717) : SumSevenCubes 717 :=
  ⟨![6, 5, 5, 5, 5, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_718 (h8 : ¬ 8 ∣ 718) : SumSevenCubes 718 :=
  ⟨![6, 5, 5, 5, 5, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_719 (h8 : ¬ 8 ∣ 719) : SumSevenCubes 719 :=
  ⟨![6, 5, 5, 5, 4, 4, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_720 (h8 : ¬ 8 ∣ 720) : SumSevenCubes 720 :=
  absurd (by norm_num) h8
private theorem exists_721 (h8 : ¬ 8 ∣ 721) : SumSevenCubes 721 :=
  ⟨![6, 6, 6, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_722 (h8 : ¬ 8 ∣ 722) : SumSevenCubes 722 :=
  ⟨![6, 5, 5, 4, 4, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_723 (h8 : ¬ 8 ∣ 723) : SumSevenCubes 723 :=
  ⟨![7, 5, 5, 4, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_724 (h8 : ¬ 8 ∣ 724) : SumSevenCubes 724 :=
  ⟨![6, 5, 5, 5, 5, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_725 (h8 : ¬ 8 ∣ 725) : SumSevenCubes 725 :=
  ⟨![6, 5, 5, 5, 5, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_726 (h8 : ¬ 8 ∣ 726) : SumSevenCubes 726 :=
  ⟨![7, 5, 5, 5, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_727 (h8 : ¬ 8 ∣ 727) : SumSevenCubes 727 :=
  ⟨![6, 5, 5, 5, 4, 4, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_728 (h8 : ¬ 8 ∣ 728) : SumSevenCubes 728 :=
  absurd (by norm_num) h8
private theorem exists_729 (h8 : ¬ 8 ∣ 729) : SumSevenCubes 729 :=
  ⟨![6, 6, 6, 3, 3, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_730 (h8 : ¬ 8 ∣ 730) : SumSevenCubes 730 :=
  ⟨![6, 6, 6, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_731 (h8 : ¬ 8 ∣ 731) : SumSevenCubes 731 :=
  ⟨![7, 6, 4, 3, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_732 (h8 : ¬ 8 ∣ 732) : SumSevenCubes 732 :=
  ⟨![6, 5, 5, 5, 5, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_733 (h8 : ¬ 8 ∣ 733) : SumSevenCubes 733 :=
  ⟨![8, 4, 4, 4, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_734 (h8 : ¬ 8 ∣ 734) : SumSevenCubes 734 :=
  ⟨![7, 5, 5, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_735 (h8 : ¬ 8 ∣ 735) : SumSevenCubes 735 :=
  ⟨![7, 5, 5, 5, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_736 (h8 : ¬ 8 ∣ 736) : SumSevenCubes 736 :=
  absurd (by norm_num) h8
private theorem exists_737 (h8 : ¬ 8 ∣ 737) : SumSevenCubes 737 :=
  ⟨![6, 6, 5, 5, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_738 (h8 : ¬ 8 ∣ 738) : SumSevenCubes 738 :=
  ⟨![7, 5, 5, 4, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_739 (h8 : ¬ 8 ∣ 739) : SumSevenCubes 739 :=
  ⟨![6, 6, 5, 4, 4, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_740 (h8 : ¬ 8 ∣ 740) : SumSevenCubes 740 :=
  ⟨![6, 6, 6, 4, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_741 (h8 : ¬ 8 ∣ 741) : SumSevenCubes 741 :=
  ⟨![6, 6, 6, 4, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_742 (h8 : ¬ 8 ∣ 742) : SumSevenCubes 742 :=
  ⟨![7, 5, 5, 5, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_743 (h8 : ¬ 8 ∣ 743) : SumSevenCubes 743 :=
  ⟨![6, 5, 5, 5, 5, 3, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_744 (h8 : ¬ 8 ∣ 744) : SumSevenCubes 744 :=
  absurd (by norm_num) h8
private theorem exists_745 (h8 : ¬ 8 ∣ 745) : SumSevenCubes 745 :=
  ⟨![7, 5, 5, 5, 3, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_746 (h8 : ¬ 8 ∣ 746) : SumSevenCubes 746 :=
  ⟨![6, 5, 5, 5, 4, 4, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_747 (h8 : ¬ 8 ∣ 747) : SumSevenCubes 747 :=
  ⟨![6, 6, 5, 5, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_748 (h8 : ¬ 8 ∣ 748) : SumSevenCubes 748 :=
  ⟨![6, 6, 5, 5, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_749 (h8 : ¬ 8 ∣ 749) : SumSevenCubes 749 :=
  ⟨![6, 6, 5, 4, 4, 4, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_750 (h8 : ¬ 8 ∣ 750) : SumSevenCubes 750 :=
  ⟨![5, 5, 5, 5, 5, 5, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_751 (h8 : ¬ 8 ∣ 751) : SumSevenCubes 751 :=
  ⟨![5, 5, 5, 5, 5, 5, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_752 (h8 : ¬ 8 ∣ 752) : SumSevenCubes 752 :=
  absurd (by norm_num) h8
private theorem exists_753 (h8 : ¬ 8 ∣ 753) : SumSevenCubes 753 :=
  ⟨![5, 5, 5, 5, 5, 4, 4], by simp [Fin.sum_univ_succ]⟩
private theorem exists_754 (h8 : ¬ 8 ∣ 754) : SumSevenCubes 754 :=
  ⟨![6, 6, 5, 5, 4, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_block_605_624 (n : ℕ) (hlo : 605 ≤ n) (hhi : n ≤ 624) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_605 h8
  · exact exists_606 h8
  · exact exists_607 h8
  · exact exists_608 h8
  · exact exists_609 h8
  · exact exists_610 h8
  · exact exists_611 h8
  · exact exists_612 h8
  · exact exists_613 h8
  · exact exists_614 h8
  · exact exists_615 h8
  · exact exists_616 h8
  · exact exists_617 h8
  · exact exists_618 h8
  · exact exists_619 h8
  · exact exists_620 h8
  · exact exists_621 h8
  · exact exists_622 h8
  · exact exists_623 h8
  · exact exists_624 h8
private theorem exists_block_625_644 (n : ℕ) (hlo : 625 ≤ n) (hhi : n ≤ 644) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_625 h8
  · exact exists_626 h8
  · exact exists_627 h8
  · exact exists_628 h8
  · exact exists_629 h8
  · exact exists_630 h8
  · exact exists_631 h8
  · exact exists_632 h8
  · exact exists_633 h8
  · exact exists_634 h8
  · exact exists_635 h8
  · exact exists_636 h8
  · exact exists_637 h8
  · exact exists_638 h8
  · exact exists_639 h8
  · exact exists_640 h8
  · exact exists_641 h8
  · exact exists_642 h8
  · exact exists_643 h8
  · exact exists_644 h8
private theorem exists_block_645_664 (n : ℕ) (hlo : 645 ≤ n) (hhi : n ≤ 664) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_645 h8
  · exact exists_646 h8
  · exact exists_647 h8
  · exact exists_648 h8
  · exact exists_649 h8
  · exact exists_650 h8
  · exact exists_651 h8
  · exact exists_652 h8
  · exact exists_653 h8
  · exact exists_654 h8
  · exact exists_655 h8
  · exact exists_656 h8
  · exact exists_657 h8
  · exact exists_658 h8
  · exact exists_659 h8
  · exact exists_660 h8
  · exact exists_661 h8
  · exact exists_662 h8
  · exact exists_663 h8
  · exact exists_664 h8
private theorem exists_block_665_684 (n : ℕ) (hlo : 665 ≤ n) (hhi : n ≤ 684) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_665 h8
  · exact exists_666 h8
  · exact exists_667 h8
  · exact exists_668 h8
  · exact exists_669 h8
  · exact exists_670 h8
  · exact exists_671 h8
  · exact exists_672 h8
  · exact exists_673 h8
  · exact exists_674 h8
  · exact exists_675 h8
  · exact exists_676 h8
  · exact exists_677 h8
  · exact exists_678 h8
  · exact exists_679 h8
  · exact exists_680 h8
  · exact exists_681 h8
  · exact exists_682 h8
  · exact exists_683 h8
  · exact exists_684 h8
private theorem exists_block_685_704 (n : ℕ) (hlo : 685 ≤ n) (hhi : n ≤ 704) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_685 h8
  · exact exists_686 h8
  · exact exists_687 h8
  · exact exists_688 h8
  · exact exists_689 h8
  · exact exists_690 h8
  · exact exists_691 h8
  · exact exists_692 h8
  · exact exists_693 h8
  · exact exists_694 h8
  · exact exists_695 h8
  · exact exists_696 h8
  · exact exists_697 h8
  · exact exists_698 h8
  · exact exists_699 h8
  · exact exists_700 h8
  · exact exists_701 h8
  · exact exists_702 h8
  · exact exists_703 h8
  · exact exists_704 h8
private theorem exists_block_705_724 (n : ℕ) (hlo : 705 ≤ n) (hhi : n ≤ 724) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_705 h8
  · exact exists_706 h8
  · exact exists_707 h8
  · exact exists_708 h8
  · exact exists_709 h8
  · exact exists_710 h8
  · exact exists_711 h8
  · exact exists_712 h8
  · exact exists_713 h8
  · exact exists_714 h8
  · exact exists_715 h8
  · exact exists_716 h8
  · exact exists_717 h8
  · exact exists_718 h8
  · exact exists_719 h8
  · exact exists_720 h8
  · exact exists_721 h8
  · exact exists_722 h8
  · exact exists_723 h8
  · exact exists_724 h8
private theorem exists_block_725_744 (n : ℕ) (hlo : 725 ≤ n) (hhi : n ≤ 744) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_725 h8
  · exact exists_726 h8
  · exact exists_727 h8
  · exact exists_728 h8
  · exact exists_729 h8
  · exact exists_730 h8
  · exact exists_731 h8
  · exact exists_732 h8
  · exact exists_733 h8
  · exact exists_734 h8
  · exact exists_735 h8
  · exact exists_736 h8
  · exact exists_737 h8
  · exact exists_738 h8
  · exact exists_739 h8
  · exact exists_740 h8
  · exact exists_741 h8
  · exact exists_742 h8
  · exact exists_743 h8
  · exact exists_744 h8
private theorem exists_block_745_754 (n : ℕ) (hlo : 745 ≤ n) (hhi : n ≤ 754) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_745 h8
  · exact exists_746 h8
  · exact exists_747 h8
  · exact exists_748 h8
  · exact exists_749 h8
  · exact exists_750 h8
  · exact exists_751 h8
  · exact exists_752 h8
  · exact exists_753 h8
  · exact exists_754 h8

private theorem exists_of_range (n : ℕ) (hn : 604 < n) (hN : n ≤ 754) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 625 with h625 | h625
  · exact exists_block_605_624 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h625) h8
  rcases Nat.lt_or_ge n 645 with h645 | h645
  · exact exists_block_625_644 n h625 (Nat.lt_succ_iff.mp h645) h8
  rcases Nat.lt_or_ge n 665 with h665 | h665
  · exact exists_block_645_664 n h645 (Nat.lt_succ_iff.mp h665) h8
  rcases Nat.lt_or_ge n 685 with h685 | h685
  · exact exists_block_665_684 n h665 (Nat.lt_succ_iff.mp h685) h8
  rcases Nat.lt_or_ge n 705 with h705 | h705
  · exact exists_block_685_704 n h685 (Nat.lt_succ_iff.mp h705) h8
  rcases Nat.lt_or_ge n 725 with h725 | h725
  · exact exists_block_705_724 n h705 (Nat.lt_succ_iff.mp h725) h8
  rcases Nat.lt_or_ge n 745 with h745 | h745
  · exact exists_block_725_744 n h725 (Nat.lt_succ_iff.mp h745) h8
  exact exists_block_745_754 n h745 hN h8

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 754 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop :=
  ∀ n : ℕ, 754 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hn hN h8
  exact exists_of_range n hn hN h8

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1.H2 := by
  intro h1 h2 n hn h8
  rcases Nat.lt_or_ge 754 n with h | h
  · exact h2 n h h8
  · exact h1 n hn h h8

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1
