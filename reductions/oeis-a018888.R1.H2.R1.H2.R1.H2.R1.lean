import OMAReductions.R_oeis_a018888_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018888.R1.H2.R1.H2.R1 at n = 904 (cases in [755, 904]). -/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_755 (h8 : ¬ 8 ∣ 755) : SumSevenCubes 755 :=
  ⟨![9, 2, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_756 (h8 : ¬ 8 ∣ 756) : SumSevenCubes 756 :=
  ⟨![9, 3, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_757 (h8 : ¬ 8 ∣ 757) : SumSevenCubes 757 :=
  ⟨![9, 3, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_758 (h8 : ¬ 8 ∣ 758) : SumSevenCubes 758 :=
  ⟨![9, 3, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_759 (h8 : ¬ 8 ∣ 759) : SumSevenCubes 759 :=
  ⟨![9, 3, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_760 (h8 : ¬ 8 ∣ 760) : SumSevenCubes 760 :=
  absurd (by decide) h8
private theorem exists_761 (h8 : ¬ 8 ∣ 761) : SumSevenCubes 761 :=
  ⟨![9, 3, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_762 (h8 : ¬ 8 ∣ 762) : SumSevenCubes 762 :=
  ⟨![9, 2, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_763 (h8 : ¬ 8 ∣ 763) : SumSevenCubes 763 :=
  ⟨![9, 2, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_764 (h8 : ¬ 8 ∣ 764) : SumSevenCubes 764 :=
  ⟨![9, 3, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_765 (h8 : ¬ 8 ∣ 765) : SumSevenCubes 765 :=
  ⟨![9, 3, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_766 (h8 : ¬ 8 ∣ 766) : SumSevenCubes 766 :=
  ⟨![9, 3, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_767 (h8 : ¬ 8 ∣ 767) : SumSevenCubes 767 :=
  ⟨![9, 3, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_768 (h8 : ¬ 8 ∣ 768) : SumSevenCubes 768 :=
  absurd (by decide) h8
private theorem exists_769 (h8 : ¬ 8 ∣ 769) : SumSevenCubes 769 :=
  ⟨![9, 2, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_770 (h8 : ¬ 8 ∣ 770) : SumSevenCubes 770 :=
  ⟨![9, 2, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_771 (h8 : ¬ 8 ∣ 771) : SumSevenCubes 771 :=
  ⟨![8, 6, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_772 (h8 : ¬ 8 ∣ 772) : SumSevenCubes 772 :=
  ⟨![9, 3, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_773 (h8 : ¬ 8 ∣ 773) : SumSevenCubes 773 :=
  ⟨![9, 3, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_774 (h8 : ¬ 8 ∣ 774) : SumSevenCubes 774 :=
  ⟨![9, 3, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_775 (h8 : ¬ 8 ∣ 775) : SumSevenCubes 775 :=
  ⟨![9, 3, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_776 (h8 : ¬ 8 ∣ 776) : SumSevenCubes 776 :=
  absurd (by decide) h8
private theorem exists_777 (h8 : ¬ 8 ∣ 777) : SumSevenCubes 777 :=
  ⟨![9, 2, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_778 (h8 : ¬ 8 ∣ 778) : SumSevenCubes 778 :=
  ⟨![8, 5, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_779 (h8 : ¬ 8 ∣ 779) : SumSevenCubes 779 :=
  ⟨![8, 6, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_780 (h8 : ¬ 8 ∣ 780) : SumSevenCubes 780 :=
  ⟨![9, 3, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_781 (h8 : ¬ 8 ∣ 781) : SumSevenCubes 781 :=
  ⟨![9, 3, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_782 (h8 : ¬ 8 ∣ 782) : SumSevenCubes 782 :=
  ⟨![9, 3, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_783 (h8 : ¬ 8 ∣ 783) : SumSevenCubes 783 :=
  ⟨![9, 3, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_784 (h8 : ¬ 8 ∣ 784) : SumSevenCubes 784 :=
  absurd (by decide) h8
private theorem exists_785 (h8 : ¬ 8 ∣ 785) : SumSevenCubes 785 :=
  ⟨![9, 3, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_786 (h8 : ¬ 8 ∣ 786) : SumSevenCubes 786 :=
  ⟨![9, 3, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_787 (h8 : ¬ 8 ∣ 787) : SumSevenCubes 787 :=
  ⟨![9, 3, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_788 (h8 : ¬ 8 ∣ 788) : SumSevenCubes 788 :=
  ⟨![9, 3, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_789 (h8 : ¬ 8 ∣ 789) : SumSevenCubes 789 :=
  ⟨![9, 3, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_790 (h8 : ¬ 8 ∣ 790) : SumSevenCubes 790 :=
  ⟨![8, 6, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_791 (h8 : ¬ 8 ∣ 791) : SumSevenCubes 791 :=
  ⟨![9, 3, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_792 (h8 : ¬ 8 ∣ 792) : SumSevenCubes 792 :=
  absurd (by decide) h8
private theorem exists_793 (h8 : ¬ 8 ∣ 793) : SumSevenCubes 793 :=
  ⟨![9, 4, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_794 (h8 : ¬ 8 ∣ 794) : SumSevenCubes 794 :=
  ⟨![9, 4, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_795 (h8 : ¬ 8 ∣ 795) : SumSevenCubes 795 :=
  ⟨![9, 4, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_796 (h8 : ¬ 8 ∣ 796) : SumSevenCubes 796 :=
  ⟨![9, 4, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_797 (h8 : ¬ 8 ∣ 797) : SumSevenCubes 797 :=
  ⟨![9, 4, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_798 (h8 : ¬ 8 ∣ 798) : SumSevenCubes 798 :=
  ⟨![9, 4, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_799 (h8 : ¬ 8 ∣ 799) : SumSevenCubes 799 :=
  ⟨![9, 3, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_800 (h8 : ¬ 8 ∣ 800) : SumSevenCubes 800 :=
  absurd (by decide) h8
private theorem exists_801 (h8 : ¬ 8 ∣ 801) : SumSevenCubes 801 :=
  ⟨![9, 4, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_802 (h8 : ¬ 8 ∣ 802) : SumSevenCubes 802 :=
  ⟨![9, 4, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_803 (h8 : ¬ 8 ∣ 803) : SumSevenCubes 803 :=
  ⟨![9, 4, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_804 (h8 : ¬ 8 ∣ 804) : SumSevenCubes 804 :=
  ⟨![9, 4, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_805 (h8 : ¬ 8 ∣ 805) : SumSevenCubes 805 :=
  ⟨![9, 4, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_806 (h8 : ¬ 8 ∣ 806) : SumSevenCubes 806 :=
  ⟨![8, 6, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_807 (h8 : ¬ 8 ∣ 807) : SumSevenCubes 807 :=
  ⟨![9, 3, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_808 (h8 : ¬ 8 ∣ 808) : SumSevenCubes 808 :=
  absurd (by decide) h8
private theorem exists_809 (h8 : ¬ 8 ∣ 809) : SumSevenCubes 809 :=
  ⟨![9, 4, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_810 (h8 : ¬ 8 ∣ 810) : SumSevenCubes 810 :=
  ⟨![9, 4, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_811 (h8 : ¬ 8 ∣ 811) : SumSevenCubes 811 :=
  ⟨![9, 4, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_812 (h8 : ¬ 8 ∣ 812) : SumSevenCubes 812 :=
  ⟨![9, 4, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_813 (h8 : ¬ 8 ∣ 813) : SumSevenCubes 813 :=
  ⟨![9, 3, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_814 (h8 : ¬ 8 ∣ 814) : SumSevenCubes 814 :=
  ⟨![7, 7, 5, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_815 (h8 : ¬ 8 ∣ 815) : SumSevenCubes 815 :=
  ⟨![9, 3, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_816 (h8 : ¬ 8 ∣ 816) : SumSevenCubes 816 :=
  absurd (by decide) h8
private theorem exists_817 (h8 : ¬ 8 ∣ 817) : SumSevenCubes 817 :=
  ⟨![9, 4, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_818 (h8 : ¬ 8 ∣ 818) : SumSevenCubes 818 :=
  ⟨![9, 4, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_819 (h8 : ¬ 8 ∣ 819) : SumSevenCubes 819 :=
  ⟨![9, 4, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_820 (h8 : ¬ 8 ∣ 820) : SumSevenCubes 820 :=
  ⟨![9, 4, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_821 (h8 : ¬ 8 ∣ 821) : SumSevenCubes 821 :=
  ⟨![9, 4, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_822 (h8 : ¬ 8 ∣ 822) : SumSevenCubes 822 :=
  ⟨![9, 4, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_823 (h8 : ¬ 8 ∣ 823) : SumSevenCubes 823 :=
  ⟨![9, 4, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_824 (h8 : ¬ 8 ∣ 824) : SumSevenCubes 824 :=
  absurd (by decide) h8
private theorem exists_825 (h8 : ¬ 8 ∣ 825) : SumSevenCubes 825 :=
  ⟨![9, 4, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_826 (h8 : ¬ 8 ∣ 826) : SumSevenCubes 826 :=
  ⟨![9, 4, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_827 (h8 : ¬ 8 ∣ 827) : SumSevenCubes 827 :=
  ⟨![9, 3, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_828 (h8 : ¬ 8 ∣ 828) : SumSevenCubes 828 :=
  ⟨![9, 4, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_829 (h8 : ¬ 8 ∣ 829) : SumSevenCubes 829 :=
  ⟨![9, 4, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_830 (h8 : ¬ 8 ∣ 830) : SumSevenCubes 830 :=
  ⟨![9, 4, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_831 (h8 : ¬ 8 ∣ 831) : SumSevenCubes 831 :=
  ⟨![9, 4, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_832 (h8 : ¬ 8 ∣ 832) : SumSevenCubes 832 :=
  absurd (by decide) h8
private theorem exists_833 (h8 : ¬ 8 ∣ 833) : SumSevenCubes 833 :=
  ⟨![9, 4, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_834 (h8 : ¬ 8 ∣ 834) : SumSevenCubes 834 :=
  ⟨![9, 3, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_835 (h8 : ¬ 8 ∣ 835) : SumSevenCubes 835 :=
  ⟨![8, 6, 4, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_836 (h8 : ¬ 8 ∣ 836) : SumSevenCubes 836 :=
  ⟨![9, 4, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_837 (h8 : ¬ 8 ∣ 837) : SumSevenCubes 837 :=
  ⟨![9, 4, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_838 (h8 : ¬ 8 ∣ 838) : SumSevenCubes 838 :=
  ⟨![9, 4, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_839 (h8 : ¬ 8 ∣ 839) : SumSevenCubes 839 :=
  ⟨![9, 3, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_840 (h8 : ¬ 8 ∣ 840) : SumSevenCubes 840 :=
  absurd (by decide) h8
private theorem exists_841 (h8 : ¬ 8 ∣ 841) : SumSevenCubes 841 :=
  ⟨![7, 7, 5, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_842 (h8 : ¬ 8 ∣ 842) : SumSevenCubes 842 :=
  ⟨![8, 5, 5, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_843 (h8 : ¬ 8 ∣ 843) : SumSevenCubes 843 :=
  ⟨![8, 6, 4, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_844 (h8 : ¬ 8 ∣ 844) : SumSevenCubes 844 :=
  ⟨![9, 4, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_845 (h8 : ¬ 8 ∣ 845) : SumSevenCubes 845 :=
  ⟨![9, 4, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_846 (h8 : ¬ 8 ∣ 846) : SumSevenCubes 846 :=
  ⟨![9, 3, 3, 3, 3, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_847 (h8 : ¬ 8 ∣ 847) : SumSevenCubes 847 :=
  ⟨![9, 4, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_848 (h8 : ¬ 8 ∣ 848) : SumSevenCubes 848 :=
  absurd (by decide) h8
private theorem exists_849 (h8 : ¬ 8 ∣ 849) : SumSevenCubes 849 :=
  ⟨![9, 4, 3, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_850 (h8 : ¬ 8 ∣ 850) : SumSevenCubes 850 :=
  ⟨![9, 4, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_851 (h8 : ¬ 8 ∣ 851) : SumSevenCubes 851 :=
  ⟨![8, 5, 5, 3, 3, 3, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_852 (h8 : ¬ 8 ∣ 852) : SumSevenCubes 852 :=
  ⟨![9, 4, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_853 (h8 : ¬ 8 ∣ 853) : SumSevenCubes 853 :=
  ⟨![9, 3, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_854 (h8 : ¬ 8 ∣ 854) : SumSevenCubes 854 :=
  ⟨![9, 5, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_855 (h8 : ¬ 8 ∣ 855) : SumSevenCubes 855 :=
  ⟨![9, 5, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_856 (h8 : ¬ 8 ∣ 856) : SumSevenCubes 856 :=
  absurd (by decide) h8
private theorem exists_857 (h8 : ¬ 8 ∣ 857) : SumSevenCubes 857 :=
  ⟨![9, 5, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_858 (h8 : ¬ 8 ∣ 858) : SumSevenCubes 858 :=
  ⟨![9, 5, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_859 (h8 : ¬ 8 ∣ 859) : SumSevenCubes 859 :=
  ⟨![9, 5, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_860 (h8 : ¬ 8 ∣ 860) : SumSevenCubes 860 :=
  ⟨![9, 4, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_861 (h8 : ¬ 8 ∣ 861) : SumSevenCubes 861 :=
  ⟨![9, 4, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_862 (h8 : ¬ 8 ∣ 862) : SumSevenCubes 862 :=
  ⟨![9, 5, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_863 (h8 : ¬ 8 ∣ 863) : SumSevenCubes 863 :=
  ⟨![9, 5, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_864 (h8 : ¬ 8 ∣ 864) : SumSevenCubes 864 :=
  absurd (by decide) h8
private theorem exists_865 (h8 : ¬ 8 ∣ 865) : SumSevenCubes 865 :=
  ⟨![9, 5, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_866 (h8 : ¬ 8 ∣ 866) : SumSevenCubes 866 :=
  ⟨![9, 5, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_867 (h8 : ¬ 8 ∣ 867) : SumSevenCubes 867 :=
  ⟨![9, 4, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_868 (h8 : ¬ 8 ∣ 868) : SumSevenCubes 868 :=
  ⟨![9, 4, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_869 (h8 : ¬ 8 ∣ 869) : SumSevenCubes 869 :=
  ⟨![8, 6, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_870 (h8 : ¬ 8 ∣ 870) : SumSevenCubes 870 :=
  ⟨![9, 5, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_871 (h8 : ¬ 8 ∣ 871) : SumSevenCubes 871 :=
  ⟨![9, 5, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_872 (h8 : ¬ 8 ∣ 872) : SumSevenCubes 872 :=
  absurd (by decide) h8
private theorem exists_873 (h8 : ¬ 8 ∣ 873) : SumSevenCubes 873 :=
  ⟨![9, 5, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_874 (h8 : ¬ 8 ∣ 874) : SumSevenCubes 874 :=
  ⟨![9, 4, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_875 (h8 : ¬ 8 ∣ 875) : SumSevenCubes 875 :=
  ⟨![9, 4, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_876 (h8 : ¬ 8 ∣ 876) : SumSevenCubes 876 :=
  ⟨![9, 4, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_877 (h8 : ¬ 8 ∣ 877) : SumSevenCubes 877 :=
  ⟨![8, 6, 5, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_878 (h8 : ¬ 8 ∣ 878) : SumSevenCubes 878 :=
  ⟨![9, 5, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_879 (h8 : ¬ 8 ∣ 879) : SumSevenCubes 879 :=
  ⟨![9, 5, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_880 (h8 : ¬ 8 ∣ 880) : SumSevenCubes 880 :=
  absurd (by decide) h8
private theorem exists_881 (h8 : ¬ 8 ∣ 881) : SumSevenCubes 881 :=
  ⟨![9, 5, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_882 (h8 : ¬ 8 ∣ 882) : SumSevenCubes 882 :=
  ⟨![9, 5, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_883 (h8 : ¬ 8 ∣ 883) : SumSevenCubes 883 :=
  ⟨![9, 5, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_884 (h8 : ¬ 8 ∣ 884) : SumSevenCubes 884 :=
  ⟨![9, 5, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_885 (h8 : ¬ 8 ∣ 885) : SumSevenCubes 885 :=
  ⟨![9, 5, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_886 (h8 : ¬ 8 ∣ 886) : SumSevenCubes 886 :=
  ⟨![9, 5, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_887 (h8 : ¬ 8 ∣ 887) : SumSevenCubes 887 :=
  ⟨![9, 5, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_888 (h8 : ¬ 8 ∣ 888) : SumSevenCubes 888 :=
  absurd (by decide) h8
private theorem exists_889 (h8 : ¬ 8 ∣ 889) : SumSevenCubes 889 :=
  ⟨![9, 5, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_890 (h8 : ¬ 8 ∣ 890) : SumSevenCubes 890 :=
  ⟨![9, 5, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_891 (h8 : ¬ 8 ∣ 891) : SumSevenCubes 891 :=
  ⟨![9, 5, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_892 (h8 : ¬ 8 ∣ 892) : SumSevenCubes 892 :=
  ⟨![9, 5, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_893 (h8 : ¬ 8 ∣ 893) : SumSevenCubes 893 :=
  ⟨![9, 4, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_894 (h8 : ¬ 8 ∣ 894) : SumSevenCubes 894 :=
  ⟨![9, 5, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_895 (h8 : ¬ 8 ∣ 895) : SumSevenCubes 895 :=
  ⟨![8, 7, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_896 (h8 : ¬ 8 ∣ 896) : SumSevenCubes 896 :=
  absurd (by decide) h8
private theorem exists_897 (h8 : ¬ 8 ∣ 897) : SumSevenCubes 897 :=
  ⟨![9, 5, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_898 (h8 : ¬ 8 ∣ 898) : SumSevenCubes 898 :=
  ⟨![9, 5, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_899 (h8 : ¬ 8 ∣ 899) : SumSevenCubes 899 :=
  ⟨![9, 5, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_900 (h8 : ¬ 8 ∣ 900) : SumSevenCubes 900 :=
  ⟨![9, 4, 4, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_901 (h8 : ¬ 8 ∣ 901) : SumSevenCubes 901 :=
  ⟨![9, 4, 4, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_902 (h8 : ¬ 8 ∣ 902) : SumSevenCubes 902 :=
  ⟨![9, 4, 3, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_903 (h8 : ¬ 8 ∣ 903) : SumSevenCubes 903 :=
  ⟨![8, 5, 5, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_904 (h8 : ¬ 8 ∣ 904) : SumSevenCubes 904 :=
  absurd (by decide) h8

private theorem block_755_779 (n : ℕ) (hlo : 755 ≤ n) (hhi : n ≤ 779) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
private theorem block_780_804 (n : ℕ) (hlo : 780 ≤ n) (hhi : n ≤ 804) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
private theorem block_805_829 (n : ℕ) (hlo : 805 ≤ n) (hhi : n ≤ 829) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
private theorem block_830_854 (n : ℕ) (hlo : 830 ≤ n) (hhi : n ≤ 854) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
private theorem block_855_879 (n : ℕ) (hlo : 855 ≤ n) (hhi : n ≤ 879) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
private theorem block_880_904 (n : ℕ) (hlo : 880 ≤ n) (hhi : n ≤ 904) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0

private theorem of_range (n : ℕ) (hlo : 755 ≤ n) (hN : n ≤ 904) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 780 with h780 | h780
  · exact block_755_779 n hlo (Nat.lt_succ_iff.mp h780) h0
  rcases Nat.lt_or_ge n 805 with h805 | h805
  · exact block_780_804 n h780 (Nat.lt_succ_iff.mp h805) h0
  rcases Nat.lt_or_ge n 830 with h830 | h830
  · exact block_805_829 n h805 (Nat.lt_succ_iff.mp h830) h0
  rcases Nat.lt_or_ge n 855 with h855 | h855
  · exact block_830_854 n h830 (Nat.lt_succ_iff.mp h855) h0
  rcases Nat.lt_or_ge n 880 with h880 | h880
  · exact block_855_879 n h855 (Nat.lt_succ_iff.mp h880) h0
  exact block_880_904 n h880 hN h0

def H1 : Prop := ∀ n : ℕ, 754 < n → n ≤ 904 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop := ∀ n : ℕ, 904 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 755 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 904
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1
