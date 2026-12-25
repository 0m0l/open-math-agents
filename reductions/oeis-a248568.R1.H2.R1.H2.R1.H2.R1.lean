import OMAReductions.R_oeis_a248568_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a248568.R1.H2.R1.H2.R1 at p = 900 (cases in [701, 900]). -/

namespace OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1

private theorem exists_701 (hp : Nat.Prime 701) (hnp : ¬ (2 * 701 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 701 :=
  ⟨3, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) (hnp : ¬ (2 * 702 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 702 :=
  by exact absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) (hnp : ¬ (2 * 703 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 703 :=
  by exact absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) (hnp : ¬ (2 * 704 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 704 :=
  by exact absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) (hnp : ¬ (2 * 705 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 705 :=
  by exact absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) (hnp : ¬ (2 * 706 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 706 :=
  by exact absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) (hnp : ¬ (2 * 707 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 707 :=
  by exact absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) (hnp : ¬ (2 * 708 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 708 :=
  by exact absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) (hnp : ¬ (2 * 709 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 709 :=
  ⟨19, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) (hnp : ¬ (2 * 710 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 710 :=
  by exact absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) (hnp : ¬ (2 * 711 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 711 :=
  by exact absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) (hnp : ¬ (2 * 712 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 712 :=
  by exact absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) (hnp : ¬ (2 * 713 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 713 :=
  by exact absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) (hnp : ¬ (2 * 714 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 714 :=
  by exact absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) (hnp : ¬ (2 * 715 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 715 :=
  by exact absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) (hnp : ¬ (2 * 716 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 716 :=
  by exact absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) (hnp : ¬ (2 * 717 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 717 :=
  by exact absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) (hnp : ¬ (2 * 718 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 718 :=
  by exact absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) (hnp : ¬ (2 * 719 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 719 :=
  ⟨5, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) (hnp : ¬ (2 * 720 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 720 :=
  by exact absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) (hnp : ¬ (2 * 721 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 721 :=
  by exact absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) (hnp : ¬ (2 * 722 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 722 :=
  by exact absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) (hnp : ¬ (2 * 723 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 723 :=
  by exact absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) (hnp : ¬ (2 * 724 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 724 :=
  by exact absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) (hnp : ¬ (2 * 725 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 725 :=
  by exact absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) (hnp : ¬ (2 * 726 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 726 :=
  by exact absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) (hnp : ¬ (2 * 727 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 727 :=
  by exact absurd (by norm_num : Nat.Prime 1453) hnp
private theorem exists_728 (hp : Nat.Prime 728) (hnp : ¬ (2 * 728 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 728 :=
  by exact absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) (hnp : ¬ (2 * 729 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 729 :=
  by exact absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) (hnp : ¬ (2 * 730 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 730 :=
  by exact absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) (hnp : ¬ (2 * 731 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 731 :=
  by exact absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) (hnp : ¬ (2 * 732 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 732 :=
  by exact absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) (hnp : ¬ (2 * 733 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 733 :=
  ⟨7, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hp : Nat.Prime 734) (hnp : ¬ (2 * 734 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 734 :=
  by exact absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) (hnp : ¬ (2 * 735 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 735 :=
  by exact absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) (hnp : ¬ (2 * 736 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 736 :=
  by exact absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) (hnp : ¬ (2 * 737 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 737 :=
  by exact absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) (hnp : ¬ (2 * 738 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 738 :=
  by exact absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) (hnp : ¬ (2 * 739 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 739 :=
  ⟨7, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hp : Nat.Prime 740) (hnp : ¬ (2 * 740 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 740 :=
  by exact absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) (hnp : ¬ (2 * 741 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 741 :=
  by exact absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) (hnp : ¬ (2 * 742 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 742 :=
  by exact absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) (hnp : ¬ (2 * 743 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 743 :=
  ⟨3, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) (hnp : ¬ (2 * 744 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 744 :=
  by exact absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) (hnp : ¬ (2 * 745 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 745 :=
  by exact absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) (hnp : ¬ (2 * 746 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 746 :=
  by exact absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) (hnp : ¬ (2 * 747 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 747 :=
  by exact absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) (hnp : ¬ (2 * 748 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 748 :=
  by exact absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) (hnp : ¬ (2 * 749 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 749 :=
  by exact absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) (hnp : ¬ (2 * 750 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 750 :=
  by exact absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) (hnp : ¬ (2 * 751 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 751 :=
  ⟨3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hp : Nat.Prime 752) (hnp : ¬ (2 * 752 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 752 :=
  by exact absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) (hnp : ¬ (2 * 753 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 753 :=
  by exact absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) (hnp : ¬ (2 * 754 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 754 :=
  by exact absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) (hnp : ¬ (2 * 755 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 755 :=
  by exact absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) (hnp : ¬ (2 * 756 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 756 :=
  by exact absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) (hnp : ¬ (2 * 757 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 757 :=
  ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hp : Nat.Prime 758) (hnp : ¬ (2 * 758 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 758 :=
  by exact absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) (hnp : ¬ (2 * 759 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 759 :=
  by exact absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) (hnp : ¬ (2 * 760 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 760 :=
  by exact absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) (hnp : ¬ (2 * 761 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 761 :=
  ⟨11, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hp : Nat.Prime 762) (hnp : ¬ (2 * 762 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 762 :=
  by exact absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) (hnp : ¬ (2 * 763 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 763 :=
  by exact absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) (hnp : ¬ (2 * 764 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 764 :=
  by exact absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) (hnp : ¬ (2 * 765 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 765 :=
  by exact absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) (hnp : ¬ (2 * 766 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 766 :=
  by exact absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) (hnp : ¬ (2 * 767 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 767 :=
  by exact absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) (hnp : ¬ (2 * 768 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 768 :=
  by exact absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) (hnp : ¬ (2 * 769 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 769 :=
  ⟨7, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hp : Nat.Prime 770) (hnp : ¬ (2 * 770 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 770 :=
  by exact absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) (hnp : ¬ (2 * 771 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 771 :=
  by exact absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) (hnp : ¬ (2 * 772 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 772 :=
  by exact absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) (hnp : ¬ (2 * 773 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 773 :=
  ⟨3, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hp : Nat.Prime 774) (hnp : ¬ (2 * 774 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 774 :=
  by exact absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) (hnp : ¬ (2 * 775 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 775 :=
  by exact absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) (hnp : ¬ (2 * 776 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 776 :=
  by exact absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) (hnp : ¬ (2 * 777 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 777 :=
  by exact absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) (hnp : ¬ (2 * 778 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 778 :=
  by exact absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) (hnp : ¬ (2 * 779 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 779 :=
  by exact absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) (hnp : ¬ (2 * 780 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 780 :=
  by exact absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) (hnp : ¬ (2 * 781 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 781 :=
  by exact absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) (hnp : ¬ (2 * 782 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 782 :=
  by exact absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) (hnp : ¬ (2 * 783 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 783 :=
  by exact absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) (hnp : ¬ (2 * 784 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 784 :=
  by exact absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) (hnp : ¬ (2 * 785 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 785 :=
  by exact absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) (hnp : ¬ (2 * 786 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 786 :=
  by exact absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) (hnp : ¬ (2 * 787 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 787 :=
  ⟨3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hp : Nat.Prime 788) (hnp : ¬ (2 * 788 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 788 :=
  by exact absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) (hnp : ¬ (2 * 789 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 789 :=
  by exact absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) (hnp : ¬ (2 * 790 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 790 :=
  by exact absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) (hnp : ¬ (2 * 791 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 791 :=
  by exact absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) (hnp : ¬ (2 * 792 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 792 :=
  by exact absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) (hnp : ¬ (2 * 793 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 793 :=
  by exact absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) (hnp : ¬ (2 * 794 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 794 :=
  by exact absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) (hnp : ¬ (2 * 795 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 795 :=
  by exact absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) (hnp : ¬ (2 * 796 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 796 :=
  by exact absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) (hnp : ¬ (2 * 797 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 797 :=
  ⟨11, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hp : Nat.Prime 798) (hnp : ¬ (2 * 798 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 798 :=
  by exact absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) (hnp : ¬ (2 * 799 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 799 :=
  by exact absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) (hnp : ¬ (2 * 800 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 800 :=
  by exact absurd hp (by norm_num)
private theorem exists_801 (hp : Nat.Prime 801) (hnp : ¬ (2 * 801 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 801 :=
  by exact absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime 802) (hnp : ¬ (2 * 802 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 802 :=
  by exact absurd hp (by norm_num)
private theorem exists_803 (hp : Nat.Prime 803) (hnp : ¬ (2 * 803 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 803 :=
  by exact absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime 804) (hnp : ¬ (2 * 804 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 804 :=
  by exact absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime 805) (hnp : ¬ (2 * 805 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 805 :=
  by exact absurd hp (by norm_num)
private theorem exists_806 (hp : Nat.Prime 806) (hnp : ¬ (2 * 806 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 806 :=
  by exact absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime 807) (hnp : ¬ (2 * 807 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 807 :=
  by exact absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime 808) (hnp : ¬ (2 * 808 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 808 :=
  by exact absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime 809) (hnp : ¬ (2 * 809 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 809 :=
  ⟨5, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hp : Nat.Prime 810) (hnp : ¬ (2 * 810 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 810 :=
  by exact absurd hp (by norm_num)
private theorem exists_811 (hp : Nat.Prime 811) (hnp : ¬ (2 * 811 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 811 :=
  by exact absurd (by norm_num : Nat.Prime 1621) hnp
private theorem exists_812 (hp : Nat.Prime 812) (hnp : ¬ (2 * 812 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 812 :=
  by exact absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime 813) (hnp : ¬ (2 * 813 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 813 :=
  by exact absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime 814) (hnp : ¬ (2 * 814 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 814 :=
  by exact absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime 815) (hnp : ¬ (2 * 815 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 815 :=
  by exact absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime 816) (hnp : ¬ (2 * 816 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 816 :=
  by exact absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime 817) (hnp : ¬ (2 * 817 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 817 :=
  by exact absurd hp (by norm_num)
private theorem exists_818 (hp : Nat.Prime 818) (hnp : ¬ (2 * 818 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 818 :=
  by exact absurd hp (by norm_num)
private theorem exists_819 (hp : Nat.Prime 819) (hnp : ¬ (2 * 819 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 819 :=
  by exact absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime 820) (hnp : ¬ (2 * 820 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 820 :=
  by exact absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime 821) (hnp : ¬ (2 * 821 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 821 :=
  ⟨5, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hp : Nat.Prime 822) (hnp : ¬ (2 * 822 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 822 :=
  by exact absurd hp (by norm_num)
private theorem exists_823 (hp : Nat.Prime 823) (hnp : ¬ (2 * 823 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 823 :=
  ⟨19, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hp : Nat.Prime 824) (hnp : ¬ (2 * 824 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 824 :=
  by exact absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime 825) (hnp : ¬ (2 * 825 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 825 :=
  by exact absurd hp (by norm_num)
private theorem exists_826 (hp : Nat.Prime 826) (hnp : ¬ (2 * 826 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 826 :=
  by exact absurd hp (by norm_num)
private theorem exists_827 (hp : Nat.Prime 827) (hnp : ¬ (2 * 827 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 827 :=
  ⟨17, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hp : Nat.Prime 828) (hnp : ¬ (2 * 828 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 828 :=
  by exact absurd hp (by norm_num)
private theorem exists_829 (hp : Nat.Prime 829) (hnp : ¬ (2 * 829 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 829 :=
  by exact absurd (by norm_num : Nat.Prime 1657) hnp
private theorem exists_830 (hp : Nat.Prime 830) (hnp : ¬ (2 * 830 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 830 :=
  by exact absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) (hnp : ¬ (2 * 831 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 831 :=
  by exact absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) (hnp : ¬ (2 * 832 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 832 :=
  by exact absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) (hnp : ¬ (2 * 833 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 833 :=
  by exact absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) (hnp : ¬ (2 * 834 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 834 :=
  by exact absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) (hnp : ¬ (2 * 835 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 835 :=
  by exact absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) (hnp : ¬ (2 * 836 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 836 :=
  by exact absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) (hnp : ¬ (2 * 837 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 837 :=
  by exact absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) (hnp : ¬ (2 * 838 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 838 :=
  by exact absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) (hnp : ¬ (2 * 839 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 839 :=
  ⟨11, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hp : Nat.Prime 840) (hnp : ¬ (2 * 840 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 840 :=
  by exact absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) (hnp : ¬ (2 * 841 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 841 :=
  by exact absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) (hnp : ¬ (2 * 842 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 842 :=
  by exact absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) (hnp : ¬ (2 * 843 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 843 :=
  by exact absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) (hnp : ¬ (2 * 844 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 844 :=
  by exact absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) (hnp : ¬ (2 * 845 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 845 :=
  by exact absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) (hnp : ¬ (2 * 846 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 846 :=
  by exact absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) (hnp : ¬ (2 * 847 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 847 :=
  by exact absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) (hnp : ¬ (2 * 848 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 848 :=
  by exact absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) (hnp : ¬ (2 * 849 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 849 :=
  by exact absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) (hnp : ¬ (2 * 850 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 850 :=
  by exact absurd hp (by norm_num)
private theorem exists_851 (hp : Nat.Prime 851) (hnp : ¬ (2 * 851 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 851 :=
  by exact absurd hp (by norm_num)
private theorem exists_852 (hp : Nat.Prime 852) (hnp : ¬ (2 * 852 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 852 :=
  by exact absurd hp (by norm_num)
private theorem exists_853 (hp : Nat.Prime 853) (hnp : ¬ (2 * 853 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 853 :=
  ⟨7, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hp : Nat.Prime 854) (hnp : ¬ (2 * 854 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 854 :=
  by exact absurd hp (by norm_num)
private theorem exists_855 (hp : Nat.Prime 855) (hnp : ¬ (2 * 855 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 855 :=
  by exact absurd hp (by norm_num)
private theorem exists_856 (hp : Nat.Prime 856) (hnp : ¬ (2 * 856 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 856 :=
  by exact absurd hp (by norm_num)
private theorem exists_857 (hp : Nat.Prime 857) (hnp : ¬ (2 * 857 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 857 :=
  ⟨5, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hp : Nat.Prime 858) (hnp : ¬ (2 * 858 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 858 :=
  by exact absurd hp (by norm_num)
private theorem exists_859 (hp : Nat.Prime 859) (hnp : ¬ (2 * 859 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 859 :=
  ⟨19, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hp : Nat.Prime 860) (hnp : ¬ (2 * 860 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 860 :=
  by exact absurd hp (by norm_num)
private theorem exists_861 (hp : Nat.Prime 861) (hnp : ¬ (2 * 861 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 861 :=
  by exact absurd hp (by norm_num)
private theorem exists_862 (hp : Nat.Prime 862) (hnp : ¬ (2 * 862 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 862 :=
  by exact absurd hp (by norm_num)
private theorem exists_863 (hp : Nat.Prime 863) (hnp : ¬ (2 * 863 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 863 :=
  ⟨3, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hp : Nat.Prime 864) (hnp : ¬ (2 * 864 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 864 :=
  by exact absurd hp (by norm_num)
private theorem exists_865 (hp : Nat.Prime 865) (hnp : ¬ (2 * 865 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 865 :=
  by exact absurd hp (by norm_num)
private theorem exists_866 (hp : Nat.Prime 866) (hnp : ¬ (2 * 866 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 866 :=
  by exact absurd hp (by norm_num)
private theorem exists_867 (hp : Nat.Prime 867) (hnp : ¬ (2 * 867 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 867 :=
  by exact absurd hp (by norm_num)
private theorem exists_868 (hp : Nat.Prime 868) (hnp : ¬ (2 * 868 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 868 :=
  by exact absurd hp (by norm_num)
private theorem exists_869 (hp : Nat.Prime 869) (hnp : ¬ (2 * 869 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 869 :=
  by exact absurd hp (by norm_num)
private theorem exists_870 (hp : Nat.Prime 870) (hnp : ¬ (2 * 870 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 870 :=
  by exact absurd hp (by norm_num)
private theorem exists_871 (hp : Nat.Prime 871) (hnp : ¬ (2 * 871 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 871 :=
  by exact absurd hp (by norm_num)
private theorem exists_872 (hp : Nat.Prime 872) (hnp : ¬ (2 * 872 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 872 :=
  by exact absurd hp (by norm_num)
private theorem exists_873 (hp : Nat.Prime 873) (hnp : ¬ (2 * 873 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 873 :=
  by exact absurd hp (by norm_num)
private theorem exists_874 (hp : Nat.Prime 874) (hnp : ¬ (2 * 874 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 874 :=
  by exact absurd hp (by norm_num)
private theorem exists_875 (hp : Nat.Prime 875) (hnp : ¬ (2 * 875 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 875 :=
  by exact absurd hp (by norm_num)
private theorem exists_876 (hp : Nat.Prime 876) (hnp : ¬ (2 * 876 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 876 :=
  by exact absurd hp (by norm_num)
private theorem exists_877 (hp : Nat.Prime 877) (hnp : ¬ (2 * 877 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 877 :=
  by exact absurd (by norm_num : Nat.Prime 1753) hnp
private theorem exists_878 (hp : Nat.Prime 878) (hnp : ¬ (2 * 878 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 878 :=
  by exact absurd hp (by norm_num)
private theorem exists_879 (hp : Nat.Prime 879) (hnp : ¬ (2 * 879 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 879 :=
  by exact absurd hp (by norm_num)
private theorem exists_880 (hp : Nat.Prime 880) (hnp : ¬ (2 * 880 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 880 :=
  by exact absurd hp (by norm_num)
private theorem exists_881 (hp : Nat.Prime 881) (hnp : ¬ (2 * 881 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 881 :=
  ⟨3, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hp : Nat.Prime 882) (hnp : ¬ (2 * 882 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 882 :=
  by exact absurd hp (by norm_num)
private theorem exists_883 (hp : Nat.Prime 883) (hnp : ¬ (2 * 883 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 883 :=
  ⟨7, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hp : Nat.Prime 884) (hnp : ¬ (2 * 884 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 884 :=
  by exact absurd hp (by norm_num)
private theorem exists_885 (hp : Nat.Prime 885) (hnp : ¬ (2 * 885 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 885 :=
  by exact absurd hp (by norm_num)
private theorem exists_886 (hp : Nat.Prime 886) (hnp : ¬ (2 * 886 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 886 :=
  by exact absurd hp (by norm_num)
private theorem exists_887 (hp : Nat.Prime 887) (hnp : ¬ (2 * 887 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 887 :=
  ⟨41, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hp : Nat.Prime 888) (hnp : ¬ (2 * 888 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 888 :=
  by exact absurd hp (by norm_num)
private theorem exists_889 (hp : Nat.Prime 889) (hnp : ¬ (2 * 889 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 889 :=
  by exact absurd hp (by norm_num)
private theorem exists_890 (hp : Nat.Prime 890) (hnp : ¬ (2 * 890 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 890 :=
  by exact absurd hp (by norm_num)
private theorem exists_891 (hp : Nat.Prime 891) (hnp : ¬ (2 * 891 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 891 :=
  by exact absurd hp (by norm_num)
private theorem exists_892 (hp : Nat.Prime 892) (hnp : ¬ (2 * 892 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 892 :=
  by exact absurd hp (by norm_num)
private theorem exists_893 (hp : Nat.Prime 893) (hnp : ¬ (2 * 893 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 893 :=
  by exact absurd hp (by norm_num)
private theorem exists_894 (hp : Nat.Prime 894) (hnp : ¬ (2 * 894 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 894 :=
  by exact absurd hp (by norm_num)
private theorem exists_895 (hp : Nat.Prime 895) (hnp : ¬ (2 * 895 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 895 :=
  by exact absurd hp (by norm_num)
private theorem exists_896 (hp : Nat.Prime 896) (hnp : ¬ (2 * 896 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 896 :=
  by exact absurd hp (by norm_num)
private theorem exists_897 (hp : Nat.Prime 897) (hnp : ¬ (2 * 897 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 897 :=
  by exact absurd hp (by norm_num)
private theorem exists_898 (hp : Nat.Prime 898) (hnp : ¬ (2 * 898 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 898 :=
  by exact absurd hp (by norm_num)
private theorem exists_899 (hp : Nat.Prime 899) (hnp : ¬ (2 * 899 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 899 :=
  by exact absurd hp (by norm_num)
private theorem exists_900 (hp : Nat.Prime 900) (hnp : ¬ (2 * 900 - 1).Prime) : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * 900 :=
  by exact absurd hp (by norm_num)

private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
private theorem block_801_825 (p : ℕ) (hlo : 801 ≤ p) (hhi : p ≤ 825) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (p : ℕ) (hlo : 826 ≤ p) (hhi : p ≤ 850) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (p : ℕ) (hlo : 851 ≤ p) (hhi : p ≤ 875) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (p : ℕ) (hlo : 876 ≤ p) (hhi : p ≤ 900) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  interval_cases p
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1

private theorem of_range (p : ℕ) (hlo : 701 ≤ p) (hN : p ≤ 900) (h0 : p.Prime) (h1 : ¬ (2 * p - 1).Prime) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p := by
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p hlo (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge p 801 with h801 | h801
  · exact block_776_800 p h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge p 826 with h826 | h826
  · exact block_801_825 p h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge p 851 with h851 | h851
  · exact block_826_850 p h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge p 876 with h876 | h876
  · exact block_851_875 p h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 p h876 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 700 < p → p ≤ 900 → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

def H2 : Prop := ∀ p : ℕ, 900 < p → p.Prime → ¬ (2 * p - 1).Prime → ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u + v = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 701 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a248568_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 900
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a248568_R1_H2_R1_H2_R1_H2_R1
