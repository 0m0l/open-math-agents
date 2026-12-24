import OMAReductions.R_oeis_a228431_R1_H2_R1
import Mathlib

/-
  Every n with 765 ≤ n ≤ 915 and n % 5 = 0 ∨ n % 5 = 2 satisfies A228431 H2.
  The leftover is every n > 915 with n % 5 = 0 ∨ n % 5 = 2.
-/

namespace OMA.R_oeis_a228431_R1_H2_R1_H2_R1

private theorem exists_765 (_ : 765 % 5 = 0 ∨ 765 % 5 = 2) : ∃ k < 765 / 5, (((4 * 765 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_766 (hr : 766 % 5 = 0 ∨ 766 % 5 = 2) : ∃ k < 766 / 5, (((4 * 766 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_767 (_ : 767 % 5 = 0 ∨ 767 % 5 = 2) : ∃ k < 767 / 5, (((4 * 767 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨45, by norm_num, by norm_num⟩
private theorem exists_768 (hr : 768 % 5 = 0 ∨ 768 % 5 = 2) : ∃ k < 768 / 5, (((4 * 768 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_769 (hr : 769 % 5 = 0 ∨ 769 % 5 = 2) : ∃ k < 769 / 5, (((4 * 769 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_770 (_ : 770 % 5 = 0 ∨ 770 % 5 = 2) : ∃ k < 770 / 5, (((4 * 770 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_771 (hr : 771 % 5 = 0 ∨ 771 % 5 = 2) : ∃ k < 771 / 5, (((4 * 771 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_772 (_ : 772 % 5 = 0 ∨ 772 % 5 = 2) : ∃ k < 772 / 5, (((4 * 772 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_773 (hr : 773 % 5 = 0 ∨ 773 % 5 = 2) : ∃ k < 773 / 5, (((4 * 773 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_774 (hr : 774 % 5 = 0 ∨ 774 % 5 = 2) : ∃ k < 774 / 5, (((4 * 774 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_775 (_ : 775 % 5 = 0 ∨ 775 % 5 = 2) : ∃ k < 775 / 5, (((4 * 775 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_776 (hr : 776 % 5 = 0 ∨ 776 % 5 = 2) : ∃ k < 776 / 5, (((4 * 776 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_777 (_ : 777 % 5 = 0 ∨ 777 % 5 = 2) : ∃ k < 777 / 5, (((4 * 777 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_778 (hr : 778 % 5 = 0 ∨ 778 % 5 = 2) : ∃ k < 778 / 5, (((4 * 778 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_779 (hr : 779 % 5 = 0 ∨ 779 % 5 = 2) : ∃ k < 779 / 5, (((4 * 779 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_780 (_ : 780 % 5 = 0 ∨ 780 % 5 = 2) : ∃ k < 780 / 5, (((4 * 780 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_781 (hr : 781 % 5 = 0 ∨ 781 % 5 = 2) : ∃ k < 781 / 5, (((4 * 781 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_782 (_ : 782 % 5 = 0 ∨ 782 % 5 = 2) : ∃ k < 782 / 5, (((4 * 782 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨39, by norm_num, by norm_num⟩
private theorem exists_783 (hr : 783 % 5 = 0 ∨ 783 % 5 = 2) : ∃ k < 783 / 5, (((4 * 783 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_784 (hr : 784 % 5 = 0 ∨ 784 % 5 = 2) : ∃ k < 784 / 5, (((4 * 784 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_785 (_ : 785 % 5 = 0 ∨ 785 % 5 = 2) : ∃ k < 785 / 5, (((4 * 785 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_786 (hr : 786 % 5 = 0 ∨ 786 % 5 = 2) : ∃ k < 786 / 5, (((4 * 786 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_787 (_ : 787 % 5 = 0 ∨ 787 % 5 = 2) : ∃ k < 787 / 5, (((4 * 787 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_788 (hr : 788 % 5 = 0 ∨ 788 % 5 = 2) : ∃ k < 788 / 5, (((4 * 788 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_789 (hr : 789 % 5 = 0 ∨ 789 % 5 = 2) : ∃ k < 789 / 5, (((4 * 789 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_790 (_ : 790 % 5 = 0 ∨ 790 % 5 = 2) : ∃ k < 790 / 5, (((4 * 790 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_791 (hr : 791 % 5 = 0 ∨ 791 % 5 = 2) : ∃ k < 791 / 5, (((4 * 791 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_792 (_ : 792 % 5 = 0 ∨ 792 % 5 = 2) : ∃ k < 792 / 5, (((4 * 792 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_793 (hr : 793 % 5 = 0 ∨ 793 % 5 = 2) : ∃ k < 793 / 5, (((4 * 793 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_794 (hr : 794 % 5 = 0 ∨ 794 % 5 = 2) : ∃ k < 794 / 5, (((4 * 794 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_795 (_ : 795 % 5 = 0 ∨ 795 % 5 = 2) : ∃ k < 795 / 5, (((4 * 795 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_796 (hr : 796 % 5 = 0 ∨ 796 % 5 = 2) : ∃ k < 796 / 5, (((4 * 796 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_797 (_ : 797 % 5 = 0 ∨ 797 % 5 = 2) : ∃ k < 797 / 5, (((4 * 797 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨84, by norm_num, by norm_num⟩
private theorem exists_798 (hr : 798 % 5 = 0 ∨ 798 % 5 = 2) : ∃ k < 798 / 5, (((4 * 798 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_799 (hr : 799 % 5 = 0 ∨ 799 % 5 = 2) : ∃ k < 799 / 5, (((4 * 799 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_800 (_ : 800 % 5 = 0 ∨ 800 % 5 = 2) : ∃ k < 800 / 5, (((4 * 800 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_801 (hr : 801 % 5 = 0 ∨ 801 % 5 = 2) : ∃ k < 801 / 5, (((4 * 801 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_802 (_ : 802 % 5 = 0 ∨ 802 % 5 = 2) : ∃ k < 802 / 5, (((4 * 802 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_803 (hr : 803 % 5 = 0 ∨ 803 % 5 = 2) : ∃ k < 803 / 5, (((4 * 803 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_804 (hr : 804 % 5 = 0 ∨ 804 % 5 = 2) : ∃ k < 804 / 5, (((4 * 804 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_805 (_ : 805 % 5 = 0 ∨ 805 % 5 = 2) : ∃ k < 805 / 5, (((4 * 805 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_806 (hr : 806 % 5 = 0 ∨ 806 % 5 = 2) : ∃ k < 806 / 5, (((4 * 806 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_807 (_ : 807 % 5 = 0 ∨ 807 % 5 = 2) : ∃ k < 807 / 5, (((4 * 807 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨25, by norm_num, by norm_num⟩
private theorem exists_808 (hr : 808 % 5 = 0 ∨ 808 % 5 = 2) : ∃ k < 808 / 5, (((4 * 808 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_809 (hr : 809 % 5 = 0 ∨ 809 % 5 = 2) : ∃ k < 809 / 5, (((4 * 809 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_810 (_ : 810 % 5 = 0 ∨ 810 % 5 = 2) : ∃ k < 810 / 5, (((4 * 810 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_811 (hr : 811 % 5 = 0 ∨ 811 % 5 = 2) : ∃ k < 811 / 5, (((4 * 811 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_812 (_ : 812 % 5 = 0 ∨ 812 % 5 = 2) : ∃ k < 812 / 5, (((4 * 812 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_813 (hr : 813 % 5 = 0 ∨ 813 % 5 = 2) : ∃ k < 813 / 5, (((4 * 813 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_814 (hr : 814 % 5 = 0 ∨ 814 % 5 = 2) : ∃ k < 814 / 5, (((4 * 814 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_815 (_ : 815 % 5 = 0 ∨ 815 % 5 = 2) : ∃ k < 815 / 5, (((4 * 815 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨57, by norm_num, by norm_num⟩
private theorem exists_816 (hr : 816 % 5 = 0 ∨ 816 % 5 = 2) : ∃ k < 816 / 5, (((4 * 816 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_817 (_ : 817 % 5 = 0 ∨ 817 % 5 = 2) : ∃ k < 817 / 5, (((4 * 817 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_818 (hr : 818 % 5 = 0 ∨ 818 % 5 = 2) : ∃ k < 818 / 5, (((4 * 818 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_819 (hr : 819 % 5 = 0 ∨ 819 % 5 = 2) : ∃ k < 819 / 5, (((4 * 819 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_820 (_ : 820 % 5 = 0 ∨ 820 % 5 = 2) : ∃ k < 820 / 5, (((4 * 820 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_821 (hr : 821 % 5 = 0 ∨ 821 % 5 = 2) : ∃ k < 821 / 5, (((4 * 821 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_822 (_ : 822 % 5 = 0 ∨ 822 % 5 = 2) : ∃ k < 822 / 5, (((4 * 822 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_823 (hr : 823 % 5 = 0 ∨ 823 % 5 = 2) : ∃ k < 823 / 5, (((4 * 823 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_824 (hr : 824 % 5 = 0 ∨ 824 % 5 = 2) : ∃ k < 824 / 5, (((4 * 824 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_825 (_ : 825 % 5 = 0 ∨ 825 % 5 = 2) : ∃ k < 825 / 5, (((4 * 825 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨49, by norm_num, by norm_num⟩
private theorem exists_826 (hr : 826 % 5 = 0 ∨ 826 % 5 = 2) : ∃ k < 826 / 5, (((4 * 826 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_827 (_ : 827 % 5 = 0 ∨ 827 % 5 = 2) : ∃ k < 827 / 5, (((4 * 827 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨21, by norm_num, by norm_num⟩
private theorem exists_828 (hr : 828 % 5 = 0 ∨ 828 % 5 = 2) : ∃ k < 828 / 5, (((4 * 828 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_829 (hr : 829 % 5 = 0 ∨ 829 % 5 = 2) : ∃ k < 829 / 5, (((4 * 829 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_830 (_ : 830 % 5 = 0 ∨ 830 % 5 = 2) : ∃ k < 830 / 5, (((4 * 830 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨42, by norm_num, by norm_num⟩
private theorem exists_831 (hr : 831 % 5 = 0 ∨ 831 % 5 = 2) : ∃ k < 831 / 5, (((4 * 831 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_832 (_ : 832 % 5 = 0 ∨ 832 % 5 = 2) : ∃ k < 832 / 5, (((4 * 832 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_833 (hr : 833 % 5 = 0 ∨ 833 % 5 = 2) : ∃ k < 833 / 5, (((4 * 833 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_834 (hr : 834 % 5 = 0 ∨ 834 % 5 = 2) : ∃ k < 834 / 5, (((4 * 834 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_835 (_ : 835 % 5 = 0 ∨ 835 % 5 = 2) : ∃ k < 835 / 5, (((4 * 835 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_836 (hr : 836 % 5 = 0 ∨ 836 % 5 = 2) : ∃ k < 836 / 5, (((4 * 836 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_837 (_ : 837 % 5 = 0 ∨ 837 % 5 = 2) : ∃ k < 837 / 5, (((4 * 837 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_838 (hr : 838 % 5 = 0 ∨ 838 % 5 = 2) : ∃ k < 838 / 5, (((4 * 838 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_839 (hr : 839 % 5 = 0 ∨ 839 % 5 = 2) : ∃ k < 839 / 5, (((4 * 839 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_840 (_ : 840 % 5 = 0 ∨ 840 % 5 = 2) : ∃ k < 840 / 5, (((4 * 840 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_841 (hr : 841 % 5 = 0 ∨ 841 % 5 = 2) : ∃ k < 841 / 5, (((4 * 841 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_842 (_ : 842 % 5 = 0 ∨ 842 % 5 = 2) : ∃ k < 842 / 5, (((4 * 842 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_843 (hr : 843 % 5 = 0 ∨ 843 % 5 = 2) : ∃ k < 843 / 5, (((4 * 843 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_844 (hr : 844 % 5 = 0 ∨ 844 % 5 = 2) : ∃ k < 844 / 5, (((4 * 844 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_845 (_ : 845 % 5 = 0 ∨ 845 % 5 = 2) : ∃ k < 845 / 5, (((4 * 845 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨33, by norm_num, by norm_num⟩
private theorem exists_846 (hr : 846 % 5 = 0 ∨ 846 % 5 = 2) : ∃ k < 846 / 5, (((4 * 846 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_847 (_ : 847 % 5 = 0 ∨ 847 % 5 = 2) : ∃ k < 847 / 5, (((4 * 847 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_848 (hr : 848 % 5 = 0 ∨ 848 % 5 = 2) : ∃ k < 848 / 5, (((4 * 848 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_849 (hr : 849 % 5 = 0 ∨ 849 % 5 = 2) : ∃ k < 849 / 5, (((4 * 849 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_850 (_ : 850 % 5 = 0 ∨ 850 % 5 = 2) : ∃ k < 850 / 5, (((4 * 850 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_851 (hr : 851 % 5 = 0 ∨ 851 % 5 = 2) : ∃ k < 851 / 5, (((4 * 851 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_852 (_ : 852 % 5 = 0 ∨ 852 % 5 = 2) : ∃ k < 852 / 5, (((4 * 852 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_853 (hr : 853 % 5 = 0 ∨ 853 % 5 = 2) : ∃ k < 853 / 5, (((4 * 853 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_854 (hr : 854 % 5 = 0 ∨ 854 % 5 = 2) : ∃ k < 854 / 5, (((4 * 854 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_855 (_ : 855 % 5 = 0 ∨ 855 % 5 = 2) : ∃ k < 855 / 5, (((4 * 855 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_856 (hr : 856 % 5 = 0 ∨ 856 % 5 = 2) : ∃ k < 856 / 5, (((4 * 856 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_857 (_ : 857 % 5 = 0 ∨ 857 % 5 = 2) : ∃ k < 857 / 5, (((4 * 857 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_858 (hr : 858 % 5 = 0 ∨ 858 % 5 = 2) : ∃ k < 858 / 5, (((4 * 858 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_859 (hr : 859 % 5 = 0 ∨ 859 % 5 = 2) : ∃ k < 859 / 5, (((4 * 859 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_860 (_ : 860 % 5 = 0 ∨ 860 % 5 = 2) : ∃ k < 860 / 5, (((4 * 860 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_861 (hr : 861 % 5 = 0 ∨ 861 % 5 = 2) : ∃ k < 861 / 5, (((4 * 861 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_862 (_ : 862 % 5 = 0 ∨ 862 % 5 = 2) : ∃ k < 862 / 5, (((4 * 862 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_863 (hr : 863 % 5 = 0 ∨ 863 % 5 = 2) : ∃ k < 863 / 5, (((4 * 863 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_864 (hr : 864 % 5 = 0 ∨ 864 % 5 = 2) : ∃ k < 864 / 5, (((4 * 864 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_865 (_ : 865 % 5 = 0 ∨ 865 % 5 = 2) : ∃ k < 865 / 5, (((4 * 865 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨20, by norm_num, by norm_num⟩
private theorem exists_866 (hr : 866 % 5 = 0 ∨ 866 % 5 = 2) : ∃ k < 866 / 5, (((4 * 866 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_867 (_ : 867 % 5 = 0 ∨ 867 % 5 = 2) : ∃ k < 867 / 5, (((4 * 867 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨28, by norm_num, by norm_num⟩
private theorem exists_868 (hr : 868 % 5 = 0 ∨ 868 % 5 = 2) : ∃ k < 868 / 5, (((4 * 868 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_869 (hr : 869 % 5 = 0 ∨ 869 % 5 = 2) : ∃ k < 869 / 5, (((4 * 869 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_870 (_ : 870 % 5 = 0 ∨ 870 % 5 = 2) : ∃ k < 870 / 5, (((4 * 870 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨26, by norm_num, by norm_num⟩
private theorem exists_871 (hr : 871 % 5 = 0 ∨ 871 % 5 = 2) : ∃ k < 871 / 5, (((4 * 871 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_872 (_ : 872 % 5 = 0 ∨ 872 % 5 = 2) : ∃ k < 872 / 5, (((4 * 872 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_873 (hr : 873 % 5 = 0 ∨ 873 % 5 = 2) : ∃ k < 873 / 5, (((4 * 873 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_874 (hr : 874 % 5 = 0 ∨ 874 % 5 = 2) : ∃ k < 874 / 5, (((4 * 874 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_875 (_ : 875 % 5 = 0 ∨ 875 % 5 = 2) : ∃ k < 875 / 5, (((4 * 875 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨69, by norm_num, by norm_num⟩
private theorem exists_876 (hr : 876 % 5 = 0 ∨ 876 % 5 = 2) : ∃ k < 876 / 5, (((4 * 876 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_877 (_ : 877 % 5 = 0 ∨ 877 % 5 = 2) : ∃ k < 877 / 5, (((4 * 877 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_878 (hr : 878 % 5 = 0 ∨ 878 % 5 = 2) : ∃ k < 878 / 5, (((4 * 878 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_879 (hr : 879 % 5 = 0 ∨ 879 % 5 = 2) : ∃ k < 879 / 5, (((4 * 879 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_880 (_ : 880 % 5 = 0 ∨ 880 % 5 = 2) : ∃ k < 880 / 5, (((4 * 880 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_881 (hr : 881 % 5 = 0 ∨ 881 % 5 = 2) : ∃ k < 881 / 5, (((4 * 881 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_882 (_ : 882 % 5 = 0 ∨ 882 % 5 = 2) : ∃ k < 882 / 5, (((4 * 882 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_883 (hr : 883 % 5 = 0 ∨ 883 % 5 = 2) : ∃ k < 883 / 5, (((4 * 883 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_884 (hr : 884 % 5 = 0 ∨ 884 % 5 = 2) : ∃ k < 884 / 5, (((4 * 884 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_885 (_ : 885 % 5 = 0 ∨ 885 % 5 = 2) : ∃ k < 885 / 5, (((4 * 885 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_886 (hr : 886 % 5 = 0 ∨ 886 % 5 = 2) : ∃ k < 886 / 5, (((4 * 886 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_887 (_ : 887 % 5 = 0 ∨ 887 % 5 = 2) : ∃ k < 887 / 5, (((4 * 887 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨36, by norm_num, by norm_num⟩
private theorem exists_888 (hr : 888 % 5 = 0 ∨ 888 % 5 = 2) : ∃ k < 888 / 5, (((4 * 888 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_889 (hr : 889 % 5 = 0 ∨ 889 % 5 = 2) : ∃ k < 889 / 5, (((4 * 889 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_890 (_ : 890 % 5 = 0 ∨ 890 % 5 = 2) : ∃ k < 890 / 5, (((4 * 890 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨27, by norm_num, by norm_num⟩
private theorem exists_891 (hr : 891 % 5 = 0 ∨ 891 % 5 = 2) : ∃ k < 891 / 5, (((4 * 891 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_892 (_ : 892 % 5 = 0 ∨ 892 % 5 = 2) : ∃ k < 892 / 5, (((4 * 892 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_893 (hr : 893 % 5 = 0 ∨ 893 % 5 = 2) : ∃ k < 893 / 5, (((4 * 893 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_894 (hr : 894 % 5 = 0 ∨ 894 % 5 = 2) : ∃ k < 894 / 5, (((4 * 894 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_895 (_ : 895 % 5 = 0 ∨ 895 % 5 = 2) : ∃ k < 895 / 5, (((4 * 895 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_896 (hr : 896 % 5 = 0 ∨ 896 % 5 = 2) : ∃ k < 896 / 5, (((4 * 896 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_897 (_ : 897 % 5 = 0 ∨ 897 % 5 = 2) : ∃ k < 897 / 5, (((4 * 897 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_898 (hr : 898 % 5 = 0 ∨ 898 % 5 = 2) : ∃ k < 898 / 5, (((4 * 898 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_899 (hr : 899 % 5 = 0 ∨ 899 % 5 = 2) : ∃ k < 899 / 5, (((4 * 899 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_900 (_ : 900 % 5 = 0 ∨ 900 % 5 = 2) : ∃ k < 900 / 5, (((4 * 900 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_901 (hr : 901 % 5 = 0 ∨ 901 % 5 = 2) : ∃ k < 901 / 5, (((4 * 901 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_902 (_ : 902 % 5 = 0 ∨ 902 % 5 = 2) : ∃ k < 902 / 5, (((4 * 902 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨30, by norm_num, by norm_num⟩
private theorem exists_903 (hr : 903 % 5 = 0 ∨ 903 % 5 = 2) : ∃ k < 903 / 5, (((4 * 903 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_904 (hr : 904 % 5 = 0 ∨ 904 % 5 = 2) : ∃ k < 904 / 5, (((4 * 904 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_905 (_ : 905 % 5 = 0 ∨ 905 % 5 = 2) : ∃ k < 905 / 5, (((4 * 905 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_906 (hr : 906 % 5 = 0 ∨ 906 % 5 = 2) : ∃ k < 906 / 5, (((4 * 906 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_907 (_ : 907 % 5 = 0 ∨ 907 % 5 = 2) : ∃ k < 907 / 5, (((4 * 907 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_908 (hr : 908 % 5 = 0 ∨ 908 % 5 = 2) : ∃ k < 908 / 5, (((4 * 908 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_909 (hr : 909 % 5 = 0 ∨ 909 % 5 = 2) : ∃ k < 909 / 5, (((4 * 909 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_910 (_ : 910 % 5 = 0 ∨ 910 % 5 = 2) : ∃ k < 910 / 5, (((4 * 910 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_911 (hr : 911 % 5 = 0 ∨ 911 % 5 = 2) : ∃ k < 911 / 5, (((4 * 911 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_912 (_ : 912 % 5 = 0 ∨ 912 % 5 = 2) : ∃ k < 912 / 5, (((4 * 912 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨34, by norm_num, by norm_num⟩
private theorem exists_913 (hr : 913 % 5 = 0 ∨ 913 % 5 = 2) : ∃ k < 913 / 5, (((4 * 913 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_914 (hr : 914 % 5 = 0 ∨ 914 % 5 = 2) : ∃ k < 914 / 5, (((4 * 914 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  by omega
private theorem exists_915 (_ : 915 % 5 = 0 ∨ 915 % 5 = 2) : ∃ k < 915 / 5, (((4 * 915 + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_block_765_784 (n : ℕ) (hlo : 765 ≤ n) (hhi : n ≤ 784) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_765 hr
  · exact exists_766 hr
  · exact exists_767 hr
  · exact exists_768 hr
  · exact exists_769 hr
  · exact exists_770 hr
  · exact exists_771 hr
  · exact exists_772 hr
  · exact exists_773 hr
  · exact exists_774 hr
  · exact exists_775 hr
  · exact exists_776 hr
  · exact exists_777 hr
  · exact exists_778 hr
  · exact exists_779 hr
  · exact exists_780 hr
  · exact exists_781 hr
  · exact exists_782 hr
  · exact exists_783 hr
  · exact exists_784 hr
private theorem exists_block_785_804 (n : ℕ) (hlo : 785 ≤ n) (hhi : n ≤ 804) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_785 hr
  · exact exists_786 hr
  · exact exists_787 hr
  · exact exists_788 hr
  · exact exists_789 hr
  · exact exists_790 hr
  · exact exists_791 hr
  · exact exists_792 hr
  · exact exists_793 hr
  · exact exists_794 hr
  · exact exists_795 hr
  · exact exists_796 hr
  · exact exists_797 hr
  · exact exists_798 hr
  · exact exists_799 hr
  · exact exists_800 hr
  · exact exists_801 hr
  · exact exists_802 hr
  · exact exists_803 hr
  · exact exists_804 hr
private theorem exists_block_805_824 (n : ℕ) (hlo : 805 ≤ n) (hhi : n ≤ 824) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_805 hr
  · exact exists_806 hr
  · exact exists_807 hr
  · exact exists_808 hr
  · exact exists_809 hr
  · exact exists_810 hr
  · exact exists_811 hr
  · exact exists_812 hr
  · exact exists_813 hr
  · exact exists_814 hr
  · exact exists_815 hr
  · exact exists_816 hr
  · exact exists_817 hr
  · exact exists_818 hr
  · exact exists_819 hr
  · exact exists_820 hr
  · exact exists_821 hr
  · exact exists_822 hr
  · exact exists_823 hr
  · exact exists_824 hr
private theorem exists_block_825_844 (n : ℕ) (hlo : 825 ≤ n) (hhi : n ≤ 844) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_825 hr
  · exact exists_826 hr
  · exact exists_827 hr
  · exact exists_828 hr
  · exact exists_829 hr
  · exact exists_830 hr
  · exact exists_831 hr
  · exact exists_832 hr
  · exact exists_833 hr
  · exact exists_834 hr
  · exact exists_835 hr
  · exact exists_836 hr
  · exact exists_837 hr
  · exact exists_838 hr
  · exact exists_839 hr
  · exact exists_840 hr
  · exact exists_841 hr
  · exact exists_842 hr
  · exact exists_843 hr
  · exact exists_844 hr
private theorem exists_block_845_864 (n : ℕ) (hlo : 845 ≤ n) (hhi : n ≤ 864) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_845 hr
  · exact exists_846 hr
  · exact exists_847 hr
  · exact exists_848 hr
  · exact exists_849 hr
  · exact exists_850 hr
  · exact exists_851 hr
  · exact exists_852 hr
  · exact exists_853 hr
  · exact exists_854 hr
  · exact exists_855 hr
  · exact exists_856 hr
  · exact exists_857 hr
  · exact exists_858 hr
  · exact exists_859 hr
  · exact exists_860 hr
  · exact exists_861 hr
  · exact exists_862 hr
  · exact exists_863 hr
  · exact exists_864 hr
private theorem exists_block_865_884 (n : ℕ) (hlo : 865 ≤ n) (hhi : n ≤ 884) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_865 hr
  · exact exists_866 hr
  · exact exists_867 hr
  · exact exists_868 hr
  · exact exists_869 hr
  · exact exists_870 hr
  · exact exists_871 hr
  · exact exists_872 hr
  · exact exists_873 hr
  · exact exists_874 hr
  · exact exists_875 hr
  · exact exists_876 hr
  · exact exists_877 hr
  · exact exists_878 hr
  · exact exists_879 hr
  · exact exists_880 hr
  · exact exists_881 hr
  · exact exists_882 hr
  · exact exists_883 hr
  · exact exists_884 hr
private theorem exists_block_885_904 (n : ℕ) (hlo : 885 ≤ n) (hhi : n ≤ 904) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_885 hr
  · exact exists_886 hr
  · exact exists_887 hr
  · exact exists_888 hr
  · exact exists_889 hr
  · exact exists_890 hr
  · exact exists_891 hr
  · exact exists_892 hr
  · exact exists_893 hr
  · exact exists_894 hr
  · exact exists_895 hr
  · exact exists_896 hr
  · exact exists_897 hr
  · exact exists_898 hr
  · exact exists_899 hr
  · exact exists_900 hr
  · exact exists_901 hr
  · exact exists_902 hr
  · exact exists_903 hr
  · exact exists_904 hr
private theorem exists_block_905_915 (n : ℕ) (hlo : 905 ≤ n) (hhi : n ≤ 915) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  interval_cases n
  · exact exists_905 hr
  · exact exists_906 hr
  · exact exists_907 hr
  · exact exists_908 hr
  · exact exists_909 hr
  · exact exists_910 hr
  · exact exists_911 hr
  · exact exists_912 hr
  · exact exists_913 hr
  · exact exists_914 hr
  · exact exists_915 hr

private theorem exists_of_range (n : ℕ) (hn : 764 < n) (hN : n ≤ 915) (hr : n % 5 = 0 ∨ n % 5 = 2) :
    ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime := by
  rcases Nat.lt_or_ge n 785 with h785 | h785
  · exact exists_block_765_784 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h785) hr
  rcases Nat.lt_or_ge n 805 with h805 | h805
  · exact exists_block_785_804 n h785 (Nat.lt_succ_iff.mp h805) hr
  rcases Nat.lt_or_ge n 825 with h825 | h825
  · exact exists_block_805_824 n h805 (Nat.lt_succ_iff.mp h825) hr
  rcases Nat.lt_or_ge n 845 with h845 | h845
  · exact exists_block_825_844 n h825 (Nat.lt_succ_iff.mp h845) hr
  rcases Nat.lt_or_ge n 865 with h865 | h865
  · exact exists_block_845_864 n h845 (Nat.lt_succ_iff.mp h865) hr
  rcases Nat.lt_or_ge n 885 with h885 | h885
  · exact exists_block_865_884 n h865 (Nat.lt_succ_iff.mp h885) hr
  rcases Nat.lt_or_ge n 905 with h905 | h905
  · exact exists_block_885_904 n h885 (Nat.lt_succ_iff.mp h905) hr
  exact exists_block_905_915 n h905 hN hr

def H1 : Prop :=
  ∀ n : ℕ, 764 < n → n ≤ 915 → (n % 5 = 0 ∨ n % 5 = 2) → ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime

def H2 : Prop :=
  ∀ n : ℕ, 915 < n → (n % 5 = 0 ∨ n % 5 = 2) → ∃ k < n / 5, (((4 * n + 1) ^ 2 + (10 * k + 3) ^ 2 - 10) / 40).Prime

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact exists_of_range n hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a228431_R1_H2_R1.H2 := by
  intro h1 h2 n hn hr
  rcases Nat.lt_or_ge 915 n with h | h
  · exact h2 n h hr
  · exact h1 n hn h hr

end OMA.R_oeis_a228431_R1_H2_R1_H2_R1
