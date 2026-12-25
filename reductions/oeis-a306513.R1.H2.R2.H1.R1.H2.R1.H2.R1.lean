import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1

private theorem exists_651 (ho : Odd 651) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 651 + 2 :=
  ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (ho : Odd 652) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 652 + 2 :=
  absurd ho (by decide)
private theorem exists_653 (ho : Odd 653) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 653 + 2 :=
  ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (ho : Odd 654) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 654 + 2 :=
  absurd ho (by decide)
private theorem exists_655 (ho : Odd 655) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 655 + 2 :=
  ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (ho : Odd 656) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 656 + 2 :=
  absurd ho (by decide)
private theorem exists_657 (ho : Odd 657) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 657 + 2 :=
  ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (ho : Odd 658) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 658 + 2 :=
  absurd ho (by decide)
private theorem exists_659 (ho : Odd 659) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 659 + 2 :=
  ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (ho : Odd 660) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 660 + 2 :=
  absurd ho (by decide)
private theorem exists_661 (ho : Odd 661) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 661 + 2 :=
  ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (ho : Odd 662) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 662 + 2 :=
  absurd ho (by decide)
private theorem exists_663 (ho : Odd 663) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 663 + 2 :=
  ⟨7, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (ho : Odd 664) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 664 + 2 :=
  absurd ho (by decide)
private theorem exists_665 (ho : Odd 665) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 665 + 2 :=
  ⟨5, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (ho : Odd 666) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 666 + 2 :=
  absurd ho (by decide)
private theorem exists_667 (ho : Odd 667) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 667 + 2 :=
  ⟨17, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (ho : Odd 668) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 668 + 2 :=
  absurd ho (by decide)
private theorem exists_669 (ho : Odd 669) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 669 + 2 :=
  ⟨13, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (ho : Odd 670) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 670 + 2 :=
  absurd ho (by decide)
private theorem exists_671 (ho : Odd 671) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 671 + 2 :=
  ⟨17, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (ho : Odd 672) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 672 + 2 :=
  absurd ho (by decide)
private theorem exists_673 (ho : Odd 673) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 673 + 2 :=
  ⟨29, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (ho : Odd 674) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 674 + 2 :=
  absurd ho (by decide)
private theorem exists_675 (ho : Odd 675) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 675 + 2 :=
  ⟨31, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (ho : Odd 676) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 676 + 2 :=
  absurd ho (by decide)
private theorem exists_677 (ho : Odd 677) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 677 + 2 :=
  ⟨29, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (ho : Odd 678) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 678 + 2 :=
  absurd ho (by decide)
private theorem exists_679 (ho : Odd 679) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 679 + 2 :=
  ⟨41, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (ho : Odd 680) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 680 + 2 :=
  absurd ho (by decide)
private theorem exists_681 (ho : Odd 681) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 681 + 2 :=
  ⟨3, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (ho : Odd 682) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 682 + 2 :=
  absurd ho (by decide)
private theorem exists_683 (ho : Odd 683) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 683 + 2 :=
  ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (ho : Odd 684) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 684 + 2 :=
  absurd ho (by decide)
private theorem exists_685 (ho : Odd 685) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 685 + 2 :=
  ⟨5, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (ho : Odd 686) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 686 + 2 :=
  absurd ho (by decide)
private theorem exists_687 (ho : Odd 687) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 687 + 2 :=
  ⟨3, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (ho : Odd 688) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 688 + 2 :=
  absurd ho (by decide)
private theorem exists_689 (ho : Odd 689) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 689 + 2 :=
  ⟨7, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (ho : Odd 690) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 690 + 2 :=
  absurd ho (by decide)
private theorem exists_691 (ho : Odd 691) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 691 + 2 :=
  ⟨3, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (ho : Odd 692) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 692 + 2 :=
  absurd ho (by decide)
private theorem exists_693 (ho : Odd 693) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 693 + 2 :=
  ⟨7, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (ho : Odd 694) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 694 + 2 :=
  absurd ho (by decide)
private theorem exists_695 (ho : Odd 695) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 695 + 2 :=
  ⟨11, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (ho : Odd 696) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 696 + 2 :=
  absurd ho (by decide)
private theorem exists_697 (ho : Odd 697) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 697 + 2 :=
  ⟨23, 1373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (ho : Odd 698) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 698 + 2 :=
  absurd ho (by decide)
private theorem exists_699 (ho : Odd 699) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 699 + 2 :=
  ⟨19, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (ho : Odd 700) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 700 + 2 :=
  absurd ho (by decide)
private theorem exists_701 (ho : Odd 701) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 701 + 2 :=
  ⟨5, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (ho : Odd 702) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 702 + 2 :=
  absurd ho (by decide)
private theorem exists_703 (ho : Odd 703) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 703 + 2 :=
  ⟨41, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (ho : Odd 704) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 704 + 2 :=
  absurd ho (by decide)
private theorem exists_705 (ho : Odd 705) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 705 + 2 :=
  ⟨3, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (ho : Odd 706) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 706 + 2 :=
  absurd ho (by decide)
private theorem exists_707 (ho : Odd 707) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 707 + 2 :=
  ⟨7, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (ho : Odd 708) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 708 + 2 :=
  absurd ho (by decide)
private theorem exists_709 (ho : Odd 709) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 709 + 2 :=
  ⟨11, 1409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (ho : Odd 710) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 710 + 2 :=
  absurd ho (by decide)
private theorem exists_711 (ho : Odd 711) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 711 + 2 :=
  ⟨43, 1381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (ho : Odd 712) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 712 + 2 :=
  absurd ho (by decide)
private theorem exists_713 (ho : Odd 713) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 713 + 2 :=
  ⟨5, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (ho : Odd 714) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 714 + 2 :=
  absurd ho (by decide)
private theorem exists_715 (ho : Odd 715) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 715 + 2 :=
  ⟨3, 1429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (ho : Odd 716) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 716 + 2 :=
  absurd ho (by decide)
private theorem exists_717 (ho : Odd 717) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 717 + 2 :=
  ⟨3, 1433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (ho : Odd 718) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 718 + 2 :=
  absurd ho (by decide)
private theorem exists_719 (ho : Odd 719) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 719 + 2 :=
  ⟨7, 1433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (ho : Odd 720) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 720 + 2 :=
  absurd ho (by decide)
private theorem exists_721 (ho : Odd 721) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 721 + 2 :=
  ⟨5, 1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (ho : Odd 722) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 722 + 2 :=
  absurd ho (by decide)
private theorem exists_723 (ho : Odd 723) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 723 + 2 :=
  ⟨19, 1429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (ho : Odd 724) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 724 + 2 :=
  absurd ho (by decide)
private theorem exists_725 (ho : Odd 725) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 725 + 2 :=
  ⟨5, 1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (ho : Odd 726) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 726 + 2 :=
  absurd ho (by decide)
private theorem exists_727 (ho : Odd 727) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 727 + 2 :=
  ⟨3, 1453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (ho : Odd 728) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 728 + 2 :=
  absurd ho (by decide)
private theorem exists_729 (ho : Odd 729) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 729 + 2 :=
  ⟨7, 1453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (ho : Odd 730) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 730 + 2 :=
  absurd ho (by decide)
private theorem exists_731 (ho : Odd 731) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 731 + 2 :=
  ⟨5, 1459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (ho : Odd 732) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 732 + 2 :=
  absurd ho (by decide)
private theorem exists_733 (ho : Odd 733) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 733 + 2 :=
  ⟨17, 1451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (ho : Odd 734) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 734 + 2 :=
  absurd ho (by decide)
private theorem exists_735 (ho : Odd 735) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 735 + 2 :=
  ⟨13, 1459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (ho : Odd 736) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 736 + 2 :=
  absurd ho (by decide)
private theorem exists_737 (ho : Odd 737) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 737 + 2 :=
  ⟨5, 1471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (ho : Odd 738) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 738 + 2 :=
  absurd ho (by decide)
private theorem exists_739 (ho : Odd 739) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 739 + 2 :=
  ⟨29, 1451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (ho : Odd 740) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 740 + 2 :=
  absurd ho (by decide)
private theorem exists_741 (ho : Odd 741) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 741 + 2 :=
  ⟨3, 1481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (ho : Odd 742) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 742 + 2 :=
  absurd ho (by decide)
private theorem exists_743 (ho : Odd 743) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 743 + 2 :=
  ⟨5, 1483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (ho : Odd 744) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 744 + 2 :=
  absurd ho (by decide)
private theorem exists_745 (ho : Odd 745) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 745 + 2 :=
  ⟨3, 1489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (ho : Odd 746) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 746 + 2 :=
  absurd ho (by decide)
private theorem exists_747 (ho : Odd 747) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 747 + 2 :=
  ⟨3, 1493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (ho : Odd 748) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 748 + 2 :=
  absurd ho (by decide)
private theorem exists_749 (ho : Odd 749) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 749 + 2 :=
  ⟨7, 1493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (ho : Odd 750) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 750 + 2 :=
  absurd ho (by decide)
private theorem exists_751 (ho : Odd 751) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 751 + 2 :=
  ⟨5, 1499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (ho : Odd 752) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 752 + 2 :=
  absurd ho (by decide)
private theorem exists_753 (ho : Odd 753) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 753 + 2 :=
  ⟨19, 1489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (ho : Odd 754) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 754 + 2 :=
  absurd ho (by decide)
private theorem exists_755 (ho : Odd 755) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 755 + 2 :=
  ⟨13, 1499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (ho : Odd 756) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 756 + 2 :=
  absurd ho (by decide)
private theorem exists_757 (ho : Odd 757) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 757 + 2 :=
  ⟨5, 1511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (ho : Odd 758) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 758 + 2 :=
  absurd ho (by decide)
private theorem exists_759 (ho : Odd 759) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 759 + 2 :=
  ⟨31, 1489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (ho : Odd 760) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 760 + 2 :=
  absurd ho (by decide)
private theorem exists_761 (ho : Odd 761) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 761 + 2 :=
  ⟨13, 1511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (ho : Odd 762) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 762 + 2 :=
  absurd ho (by decide)
private theorem exists_763 (ho : Odd 763) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 763 + 2 :=
  ⟨5, 1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (ho : Odd 764) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 764 + 2 :=
  absurd ho (by decide)
private theorem exists_765 (ho : Odd 765) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 765 + 2 :=
  ⟨43, 1489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (ho : Odd 766) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 766 + 2 :=
  absurd ho (by decide)
private theorem exists_767 (ho : Odd 767) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 767 + 2 :=
  ⟨5, 1531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (ho : Odd 768) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 768 + 2 :=
  absurd ho (by decide)
private theorem exists_769 (ho : Odd 769) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 769 + 2 :=
  ⟨17, 1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (ho : Odd 770) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 770 + 2 :=
  absurd ho (by decide)
private theorem exists_771 (ho : Odd 771) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 771 + 2 :=
  ⟨13, 1531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (ho : Odd 772) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 772 + 2 :=
  absurd ho (by decide)
private theorem exists_773 (ho : Odd 773) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 773 + 2 :=
  ⟨5, 1543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (ho : Odd 774) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 774 + 2 :=
  absurd ho (by decide)
private theorem exists_775 (ho : Odd 775) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 775 + 2 :=
  ⟨3, 1549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (ho : Odd 776) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 776 + 2 :=
  absurd ho (by decide)
private theorem exists_777 (ho : Odd 777) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 777 + 2 :=
  ⟨3, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (ho : Odd 778) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 778 + 2 :=
  absurd ho (by decide)
private theorem exists_779 (ho : Odd 779) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 779 + 2 :=
  ⟨7, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (ho : Odd 780) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 780 + 2 :=
  absurd ho (by decide)
private theorem exists_781 (ho : Odd 781) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 781 + 2 :=
  ⟨5, 1559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (ho : Odd 782) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 782 + 2 :=
  absurd ho (by decide)
private theorem exists_783 (ho : Odd 783) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 783 + 2 :=
  ⟨19, 1549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (ho : Odd 784) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 784 + 2 :=
  absurd ho (by decide)
private theorem exists_785 (ho : Odd 785) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 785 + 2 :=
  ⟨5, 1567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (ho : Odd 786) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 786 + 2 :=
  absurd ho (by decide)
private theorem exists_787 (ho : Odd 787) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 787 + 2 :=
  ⟨5, 1571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (ho : Odd 788) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 788 + 2 :=
  absurd ho (by decide)
private theorem exists_789 (ho : Odd 789) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 789 + 2 :=
  ⟨13, 1567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (ho : Odd 790) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 790 + 2 :=
  absurd ho (by decide)
private theorem exists_791 (ho : Odd 791) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 791 + 2 :=
  ⟨5, 1579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (ho : Odd 792) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 792 + 2 :=
  absurd ho (by decide)
private theorem exists_793 (ho : Odd 793) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 793 + 2 :=
  ⟨5, 1583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (ho : Odd 794) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 794 + 2 :=
  absurd ho (by decide)
private theorem exists_795 (ho : Odd 795) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 795 + 2 :=
  ⟨13, 1579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (ho : Odd 796) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 796 + 2 :=
  absurd ho (by decide)
private theorem exists_797 (ho : Odd 797) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 797 + 2 :=
  ⟨13, 1583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (ho : Odd 798) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 798 + 2 :=
  absurd ho (by decide)
private theorem exists_799 (ho : Odd 799) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 799 + 2 :=
  ⟨3, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (ho : Odd 800) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 800 + 2 :=
  absurd ho (by decide)

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0
  exact block_776_800 n h776 hN h0

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 800 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1
