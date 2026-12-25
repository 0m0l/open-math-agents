import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 651 :=
  ⟨0, 0, 21, by norm_num⟩
private theorem exists_652 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 652 :=
  ⟨1, 0, 21, by norm_num⟩
private theorem exists_653 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 653 :=
  ⟨3, 10, 13, by norm_num⟩
private theorem exists_654 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 654 :=
  ⟨0, 4, 20, by norm_num⟩
private theorem exists_655 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 655 :=
  ⟨0, 1, 21, by norm_num⟩
private theorem exists_656 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 656 :=
  ⟨1, 1, 21, by norm_num⟩
private theorem exists_657 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 657 :=
  ⟨2, 4, 20, by norm_num⟩
private theorem exists_658 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 658 :=
  ⟨2, 1, 21, by norm_num⟩
private theorem exists_659 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 659 :=
  ⟨12, 12, 2, by norm_num⟩
private theorem exists_660 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 660 :=
  ⟨0, 11, 11, by norm_num⟩
private theorem exists_661 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 661 :=
  ⟨1, 11, 11, by norm_num⟩
private theorem exists_662 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 662 :=
  ⟨5, 10, 13, by norm_num⟩
private theorem exists_663 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 663 :=
  ⟨2, 11, 11, by norm_num⟩
private theorem exists_664 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 664 :=
  ⟨4, 4, 20, by norm_num⟩
private theorem exists_665 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 665 :=
  ⟨4, 1, 21, by norm_num⟩
private theorem exists_666 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 666 :=
  ⟨3, 11, 11, by norm_num⟩
private theorem exists_667 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 667 :=
  ⟨0, 2, 21, by norm_num⟩
private theorem exists_668 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 668 :=
  ⟨0, 12, 8, by norm_num⟩
private theorem exists_669 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 669 :=
  ⟨1, 12, 8, by norm_num⟩
private theorem exists_670 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 670 :=
  ⟨2, 2, 21, by norm_num⟩
private theorem exists_671 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 671 :=
  ⟨2, 12, 8, by norm_num⟩
private theorem exists_672 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 672 :=
  ⟨6, 0, 21, by norm_num⟩
private theorem exists_673 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 673 :=
  ⟨0, 7, 18, by norm_num⟩
private theorem exists_674 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 674 :=
  ⟨1, 7, 18, by norm_num⟩
private theorem exists_675 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 675 :=
  ⟨5, 11, 11, by norm_num⟩
private theorem exists_676 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 676 :=
  ⟨0, 6, 19, by norm_num⟩
private theorem exists_677 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 677 :=
  ⟨0, 13, 1, by norm_num⟩
private theorem exists_678 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 678 :=
  ⟨1, 13, 1, by norm_num⟩
private theorem exists_679 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 679 :=
  ⟨2, 6, 19, by norm_num⟩
private theorem exists_680 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 680 :=
  ⟨2, 13, 1, by norm_num⟩
private theorem exists_681 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 681 :=
  ⟨0, 8, 17, by norm_num⟩
private theorem exists_682 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 682 :=
  ⟨1, 8, 17, by norm_num⟩
private theorem exists_683 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 683 :=
  ⟨3, 13, 1, by norm_num⟩
private theorem exists_684 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 684 :=
  ⟨2, 8, 17, by norm_num⟩
private theorem exists_685 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 685 :=
  ⟨13, 1, 20, by norm_num⟩
private theorem exists_686 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 686 :=
  ⟨4, 6, 19, by norm_num⟩
private theorem exists_687 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 687 :=
  ⟨0, 3, 21, by norm_num⟩
private theorem exists_688 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 688 :=
  ⟨0, 13, 3, by norm_num⟩
private theorem exists_689 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 689 :=
  ⟨1, 13, 3, by norm_num⟩
private theorem exists_690 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 690 :=
  ⟨0, 5, 20, by norm_num⟩
private theorem exists_691 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 691 :=
  ⟨1, 5, 20, by norm_num⟩
private theorem exists_692 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 692 :=
  ⟨5, 13, 1, by norm_num⟩
private theorem exists_693 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 693 :=
  ⟨0, 12, 9, by norm_num⟩
private theorem exists_694 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 694 :=
  ⟨0, 11, 12, by norm_num⟩
private theorem exists_695 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 695 :=
  ⟨1, 11, 12, by norm_num⟩
private theorem exists_696 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 696 :=
  ⟨2, 12, 9, by norm_num⟩
private theorem exists_697 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 697 :=
  ⟨2, 11, 12, by norm_num⟩
private theorem exists_698 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 698 :=
  ⟨0, 13, 4, by norm_num⟩
private theorem exists_699 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 699 :=
  ⟨1, 13, 4, by norm_num⟩
private theorem exists_700 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 700 :=
  ⟨0, 9, 16, by norm_num⟩
private theorem exists_701 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 701 :=
  ⟨1, 9, 16, by norm_num⟩
private theorem exists_702 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 702 :=
  ⟨5, 3, 21, by norm_num⟩
private theorem exists_703 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 703 :=
  ⟨2, 9, 16, by norm_num⟩
private theorem exists_704 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 704 :=
  ⟨3, 13, 4, by norm_num⟩
private theorem exists_705 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 705 :=
  ⟨5, 5, 20, by norm_num⟩
private theorem exists_706 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 706 :=
  ⟨3, 9, 16, by norm_num⟩
private theorem exists_707 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 707 :=
  ⟨12, 11, 10, by norm_num⟩
private theorem exists_708 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 708 :=
  ⟨4, 13, 4, by norm_num⟩
private theorem exists_709 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 709 :=
  ⟨5, 11, 12, by norm_num⟩
private theorem exists_710 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 710 :=
  ⟨4, 9, 16, by norm_num⟩
private theorem exists_711 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 711 :=
  ⟨0, 13, 5, by norm_num⟩
private theorem exists_712 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 712 :=
  ⟨1, 13, 5, by norm_num⟩
private theorem exists_713 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 713 :=
  ⟨5, 13, 4, by norm_num⟩
private theorem exists_714 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 714 :=
  ⟨2, 13, 5, by norm_num⟩
private theorem exists_715 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 715 :=
  ⟨0, 0, 22, by norm_num⟩
private theorem exists_716 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 716 :=
  ⟨1, 0, 22, by norm_num⟩
private theorem exists_717 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 717 :=
  ⟨3, 13, 5, by norm_num⟩
private theorem exists_718 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 718 :=
  ⟨2, 0, 22, by norm_num⟩
private theorem exists_719 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 719 :=
  ⟨0, 1, 22, by norm_num⟩
private theorem exists_720 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 720 :=
  ⟨1, 1, 22, by norm_num⟩
private theorem exists_721 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 721 :=
  ⟨0, 12, 10, by norm_num⟩
private theorem exists_722 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 722 :=
  ⟨1, 12, 10, by norm_num⟩
private theorem exists_723 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 723 :=
  ⟨8, 3, 21, by norm_num⟩
private theorem exists_724 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 724 :=
  ⟨2, 12, 10, by norm_num⟩
private theorem exists_725 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 725 :=
  ⟨3, 1, 22, by norm_num⟩
private theorem exists_726 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 726 :=
  ⟨5, 13, 5, by norm_num⟩
private theorem exists_727 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 727 :=
  ⟨0, 13, 6, by norm_num⟩
private theorem exists_728 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 728 :=
  ⟨0, 7, 19, by norm_num⟩
private theorem exists_729 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 729 :=
  ⟨1, 7, 19, by norm_num⟩
private theorem exists_730 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 730 :=
  ⟨0, 10, 15, by norm_num⟩
private theorem exists_731 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 731 :=
  ⟨0, 2, 22, by norm_num⟩
private theorem exists_732 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 732 :=
  ⟨1, 2, 22, by norm_num⟩
private theorem exists_733 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 733 :=
  ⟨0, 8, 18, by norm_num⟩
private theorem exists_734 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 734 :=
  ⟨0, 6, 20, by norm_num⟩
private theorem exists_735 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 735 :=
  ⟨1, 6, 20, by norm_num⟩
private theorem exists_736 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 736 :=
  ⟨2, 8, 18, by norm_num⟩
private theorem exists_737 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 737 :=
  ⟨2, 6, 20, by norm_num⟩
private theorem exists_738 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 738 :=
  ⟨4, 7, 19, by norm_num⟩
private theorem exists_739 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 739 :=
  ⟨3, 8, 18, by norm_num⟩
private theorem exists_740 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 740 :=
  ⟨3, 6, 20, by norm_num⟩
private theorem exists_741 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 741 :=
  ⟨4, 2, 22, by norm_num⟩
private theorem exists_742 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 742 :=
  ⟨5, 13, 6, by norm_num⟩
private theorem exists_743 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 743 :=
  ⟨4, 8, 18, by norm_num⟩
private theorem exists_744 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 744 :=
  ⟨4, 6, 20, by norm_num⟩
private theorem exists_745 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 745 :=
  ⟨5, 10, 15, by norm_num⟩
private theorem exists_746 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 746 :=
  ⟨0, 13, 7, by norm_num⟩
private theorem exists_747 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 747 :=
  ⟨1, 13, 7, by norm_num⟩
private theorem exists_748 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 748 :=
  ⟨5, 8, 18, by norm_num⟩
private theorem exists_749 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 749 :=
  ⟨0, 9, 17, by norm_num⟩
private theorem exists_750 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 750 :=
  ⟨1, 9, 17, by norm_num⟩
private theorem exists_751 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 751 :=
  ⟨0, 3, 22, by norm_num⟩
private theorem exists_752 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 752 :=
  ⟨0, 12, 11, by norm_num⟩
private theorem exists_753 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 753 :=
  ⟨1, 12, 11, by norm_num⟩
private theorem exists_754 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 754 :=
  ⟨2, 3, 22, by norm_num⟩
private theorem exists_755 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 755 :=
  ⟨2, 12, 11, by norm_num⟩
private theorem exists_756 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 756 :=
  ⟨4, 13, 7, by norm_num⟩
private theorem exists_757 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 757 :=
  ⟨3, 3, 22, by norm_num⟩
private theorem exists_758 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 758 :=
  ⟨3, 12, 11, by norm_num⟩
private theorem exists_759 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 759 :=
  ⟨4, 9, 17, by norm_num⟩
private theorem exists_760 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 760 :=
  ⟨9, 0, 22, by norm_num⟩
private theorem exists_761 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 761 :=
  ⟨4, 3, 22, by norm_num⟩
private theorem exists_762 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 762 :=
  ⟨4, 12, 11, by norm_num⟩
private theorem exists_763 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 763 :=
  ⟨8, 13, 6, by norm_num⟩
private theorem exists_764 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 764 :=
  ⟨5, 9, 17, by norm_num⟩
private theorem exists_765 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 765 :=
  ⟨12, 3, 21, by norm_num⟩
private theorem exists_766 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 766 :=
  ⟨5, 3, 22, by norm_num⟩
private theorem exists_767 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 767 :=
  ⟨5, 12, 11, by norm_num⟩
private theorem exists_768 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 768 :=
  ⟨0, 13, 8, by norm_num⟩
private theorem exists_769 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 769 :=
  ⟨1, 13, 8, by norm_num⟩
private theorem exists_770 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 770 :=
  ⟨6, 9, 17, by norm_num⟩
private theorem exists_771 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 771 :=
  ⟨0, 11, 14, by norm_num⟩
private theorem exists_772 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 772 :=
  ⟨1, 11, 14, by norm_num⟩
private theorem exists_773 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 773 :=
  ⟨6, 12, 11, by norm_num⟩
private theorem exists_774 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 774 :=
  ⟨2, 11, 14, by norm_num⟩
private theorem exists_775 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 775 :=
  ⟨9, 10, 15, by norm_num⟩
private theorem exists_776 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 776 :=
  ⟨0, 10, 16, by norm_num⟩
private theorem exists_777 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 777 :=
  ⟨1, 10, 16, by norm_num⟩
private theorem exists_778 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 778 :=
  ⟨4, 13, 8, by norm_num⟩
private theorem exists_779 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 779 :=
  ⟨0, 4, 22, by norm_num⟩
private theorem exists_780 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 780 :=
  ⟨1, 4, 22, by norm_num⟩
private theorem exists_781 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 781 :=
  ⟨4, 11, 14, by norm_num⟩
private theorem exists_782 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 782 :=
  ⟨0, 0, 23, by norm_num⟩
private theorem exists_783 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 783 :=
  ⟨1, 0, 23, by norm_num⟩
private theorem exists_784 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 784 :=
  ⟨0, 14, 0, by norm_num⟩
private theorem exists_785 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 785 :=
  ⟨0, 14, 1, by norm_num⟩
private theorem exists_786 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 786 :=
  ⟨0, 1, 23, by norm_num⟩
private theorem exists_787 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 787 :=
  ⟨1, 1, 23, by norm_num⟩
private theorem exists_788 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 788 :=
  ⟨0, 8, 19, by norm_num⟩
private theorem exists_789 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 789 :=
  ⟨0, 14, 2, by norm_num⟩
private theorem exists_790 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 790 :=
  ⟨1, 14, 2, by norm_num⟩
private theorem exists_791 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 791 :=
  ⟨2, 8, 19, by norm_num⟩
private theorem exists_792 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 792 :=
  ⟨2, 14, 2, by norm_num⟩
private theorem exists_793 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 793 :=
  ⟨0, 13, 9, by norm_num⟩
private theorem exists_794 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 794 :=
  ⟨1, 13, 9, by norm_num⟩
private theorem exists_795 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 795 :=
  ⟨0, 6, 21, by norm_num⟩
private theorem exists_796 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 796 :=
  ⟨0, 14, 3, by norm_num⟩
private theorem exists_797 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 797 :=
  ⟨1, 14, 3, by norm_num⟩
private theorem exists_798 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 798 :=
  ⟨0, 2, 23, by norm_num⟩
private theorem exists_799 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 799 :=
  ⟨1, 2, 23, by norm_num⟩
private theorem exists_800 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 800 :=
  ⟨5, 14, 1, by norm_num⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776)
  exact block_776_800 n h776 hN

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 800 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1
