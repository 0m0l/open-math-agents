import OMAReductions.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Cert282192
open OMA.S_oeis_a282192

private theorem semi {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    IsSquarefreeSemiprime (a*b) := by
  have hc : a.Coprime b := (Nat.coprime_primes ha hb).2 hne
  refine ⟨(Nat.squarefree_mul hc).2 ⟨ha.squarefree, hb.squarefree⟩, ?_⟩
  rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
  rfl

private theorem pr_2 : Nat.Prime 2 := by norm_num
private theorem pr_3 : Nat.Prime 3 := by norm_num
private theorem pr_5 : Nat.Prime 5 := by norm_num
private theorem pr_7 : Nat.Prime 7 := by norm_num
private theorem pr_11 : Nat.Prime 11 := by norm_num
private theorem pr_13 : Nat.Prime 13 := by norm_num
private theorem pr_17 : Nat.Prime 17 := by norm_num
private theorem pr_19 : Nat.Prime 19 := by norm_num
private theorem pr_23 : Nat.Prime 23 := by norm_num
private theorem pr_29 : Nat.Prime 29 := by norm_num
private theorem pr_31 : Nat.Prime 31 := by norm_num
private theorem pr_37 : Nat.Prime 37 := by norm_num
private theorem pr_653 : Nat.Prime 653 := by norm_num
private theorem pr_661 : Nat.Prime 661 := by norm_num
private theorem pr_677 : Nat.Prime 677 := by norm_num
private theorem pr_701 : Nat.Prime 701 := by norm_num
private theorem pr_719 : Nat.Prime 719 := by norm_num
private theorem pr_727 : Nat.Prime 727 := by norm_num
private theorem pr_733 : Nat.Prime 733 := by norm_num
private theorem pr_739 : Nat.Prime 739 := by norm_num
private theorem pr_743 : Nat.Prime 743 := by norm_num
private theorem pr_751 : Nat.Prime 751 := by norm_num
private theorem pr_757 : Nat.Prime 757 := by norm_num
private theorem pr_761 : Nat.Prime 761 := by norm_num
private theorem pr_769 : Nat.Prime 769 := by norm_num
private theorem pr_773 : Nat.Prime 773 := by norm_num
private theorem pr_787 : Nat.Prime 787 := by norm_num
private theorem pr_797 : Nat.Prime 797 := by norm_num
private theorem pr_809 : Nat.Prime 809 := by norm_num
private theorem pr_811 : Nat.Prime 811 := by norm_num
private theorem pr_821 : Nat.Prime 821 := by norm_num
private theorem pr_823 : Nat.Prime 823 := by norm_num
private theorem pr_827 : Nat.Prime 827 := by norm_num
private theorem pr_829 : Nat.Prime 829 := by norm_num
private theorem pr_839 : Nat.Prime 839 := by norm_num
private theorem pr_853 : Nat.Prime 853 := by norm_num
private theorem pr_857 : Nat.Prime 857 := by norm_num
private theorem pr_859 : Nat.Prime 859 := by norm_num
private theorem pr_863 : Nat.Prime 863 := by norm_num
private theorem pr_877 : Nat.Prime 877 := by norm_num
private theorem pr_881 : Nat.Prime 881 := by norm_num
private theorem pr_883 : Nat.Prime 883 := by norm_num
private theorem pr_887 : Nat.Prime 887 := by norm_num
private theorem pr_907 : Nat.Prime 907 := by norm_num
private theorem pr_911 : Nat.Prime 911 := by norm_num
private theorem pr_919 : Nat.Prime 919 := by norm_num
private theorem pr_929 : Nat.Prime 929 := by norm_num
private theorem pr_937 : Nat.Prime 937 := by norm_num
private theorem pr_941 : Nat.Prime 941 := by norm_num
private theorem pr_947 : Nat.Prime 947 := by norm_num
private theorem pr_953 : Nat.Prime 953 := by norm_num
private theorem pr_967 : Nat.Prime 967 := by norm_num
private theorem pr_971 : Nat.Prime 971 := by norm_num
private theorem pr_977 : Nat.Prime 977 := by norm_num
private theorem pr_983 : Nat.Prime 983 := by norm_num
private theorem pr_991 : Nat.Prime 991 := by norm_num
private theorem pr_997 : Nat.Prime 997 := by norm_num
private theorem pr_1009 : Nat.Prime 1009 := by norm_num
private theorem pr_1013 : Nat.Prime 1013 := by norm_num
private theorem pr_1019 : Nat.Prime 1019 := by norm_num
private theorem pr_1021 : Nat.Prime 1021 := by norm_num
private theorem pr_1031 : Nat.Prime 1031 := by norm_num
private theorem pr_1033 : Nat.Prime 1033 := by norm_num
private theorem pr_1039 : Nat.Prime 1039 := by norm_num

private def P (n : ℕ) : Prop := ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m
private theorem at_751 : P 751 := ⟨677, 2*37, pr_677, semi pr_2 pr_37 (by decide), by decide⟩
private theorem at_752 : P 752 := ⟨719, 3*11, pr_719, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_753 : P 753 := ⟨743, 2*5, pr_743, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_754 : P 754 := ⟨739, 3*5, pr_739, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_755 : P 755 := ⟨733, 2*11, pr_733, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_756 : P 756 := ⟨701, 5*11, pr_701, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_757 : P 757 := ⟨751, 2*3, pr_751, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_758 : P 758 := ⟨743, 3*5, pr_743, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_759 : P 759 := ⟨733, 2*13, pr_733, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_760 : P 760 := ⟨739, 3*7, pr_739, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_761 : P 761 := ⟨751, 2*5, pr_751, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_762 : P 762 := ⟨727, 5*7, pr_727, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_763 : P 763 := ⟨757, 2*3, pr_757, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_764 : P 764 := ⟨743, 3*7, pr_743, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_765 : P 765 := ⟨751, 2*7, pr_751, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_766 : P 766 := ⟨751, 3*5, pr_751, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_767 : P 767 := ⟨761, 2*3, pr_761, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_768 : P 768 := ⟨733, 5*7, pr_733, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_769 : P 769 := ⟨743, 2*13, pr_743, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_770 : P 770 := ⟨719, 3*17, pr_719, semi pr_3 pr_17 (by decide), by decide⟩
private theorem at_771 : P 771 := ⟨761, 2*5, pr_761, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_772 : P 772 := ⟨757, 3*5, pr_757, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_773 : P 773 := ⟨751, 2*11, pr_751, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_774 : P 774 := ⟨739, 5*7, pr_739, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_775 : P 775 := ⟨769, 2*3, pr_769, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_776 : P 776 := ⟨761, 3*5, pr_761, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_777 : P 777 := ⟨751, 2*13, pr_751, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_778 : P 778 := ⟨757, 3*7, pr_757, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_779 : P 779 := ⟨773, 2*3, pr_773, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_780 : P 780 := ⟨661, 7*17, pr_661, semi pr_7 pr_17 (by decide), by decide⟩
private theorem at_781 : P 781 := ⟨743, 2*19, pr_743, semi pr_2 pr_19 (by decide), by decide⟩
private theorem at_782 : P 782 := ⟨761, 3*7, pr_761, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_783 : P 783 := ⟨773, 2*5, pr_773, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_784 : P 784 := ⟨769, 3*5, pr_769, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_785 : P 785 := ⟨751, 2*17, pr_751, semi pr_2 pr_17 (by decide), by decide⟩
private theorem at_786 : P 786 := ⟨751, 5*7, pr_751, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_787 : P 787 := ⟨773, 2*7, pr_773, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_788 : P 788 := ⟨773, 3*5, pr_773, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_789 : P 789 := ⟨751, 2*19, pr_751, semi pr_2 pr_19 (by decide), by decide⟩
private theorem at_790 : P 790 := ⟨769, 3*7, pr_769, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_791 : P 791 := ⟨769, 2*11, pr_769, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_792 : P 792 := ⟨757, 5*7, pr_757, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_793 : P 793 := ⟨787, 2*3, pr_787, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_794 : P 794 := ⟨773, 3*7, pr_773, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_795 : P 795 := ⟨773, 2*11, pr_773, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_796 : P 796 := ⟨761, 5*7, pr_761, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_797 : P 797 := ⟨787, 2*5, pr_787, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_798 : P 798 := ⟨743, 5*11, pr_743, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_799 : P 799 := ⟨773, 2*13, pr_773, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_800 : P 800 := ⟨761, 3*13, pr_761, semi pr_3 pr_13 (by decide), by decide⟩
private theorem at_801 : P 801 := ⟨787, 2*7, pr_787, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_802 : P 802 := ⟨787, 3*5, pr_787, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_803 : P 803 := ⟨797, 2*3, pr_797, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_804 : P 804 := ⟨769, 5*7, pr_769, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_805 : P 805 := ⟨743, 2*31, pr_743, semi pr_2 pr_31 (by decide), by decide⟩
private theorem at_806 : P 806 := ⟨773, 3*11, pr_773, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_807 : P 807 := ⟨797, 2*5, pr_797, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_808 : P 808 := ⟨787, 3*7, pr_787, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_809 : P 809 := ⟨787, 2*11, pr_787, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_810 : P 810 := ⟨733, 7*11, pr_733, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_811 : P 811 := ⟨797, 2*7, pr_797, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_812 : P 812 := ⟨797, 3*5, pr_797, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_813 : P 813 := ⟨787, 2*13, pr_787, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_814 : P 814 := ⟨757, 3*19, pr_757, semi pr_3 pr_19 (by decide), by decide⟩
private theorem at_815 : P 815 := ⟨809, 2*3, pr_809, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_816 : P 816 := ⟨761, 5*11, pr_761, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_817 : P 817 := ⟨811, 2*3, pr_811, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_818 : P 818 := ⟨797, 3*7, pr_797, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_819 : P 819 := ⟨809, 2*5, pr_809, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_820 : P 820 := ⟨787, 3*11, pr_787, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_821 : P 821 := ⟨811, 2*5, pr_811, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_822 : P 822 := ⟨787, 5*7, pr_787, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_823 : P 823 := ⟨809, 2*7, pr_809, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_824 : P 824 := ⟨809, 3*5, pr_809, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_825 : P 825 := ⟨811, 2*7, pr_811, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_826 : P 826 := ⟨811, 3*5, pr_811, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_827 : P 827 := ⟨821, 2*3, pr_821, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_828 : P 828 := ⟨773, 5*11, pr_773, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_829 : P 829 := ⟨823, 2*3, pr_823, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_830 : P 830 := ⟨809, 3*7, pr_809, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_831 : P 831 := ⟨821, 2*5, pr_821, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_832 : P 832 := ⟨811, 3*7, pr_811, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_833 : P 833 := ⟨827, 2*3, pr_827, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_834 : P 834 := ⟨769, 5*13, pr_769, semi pr_5 pr_13 (by decide), by decide⟩
private theorem at_835 : P 835 := ⟨829, 2*3, pr_829, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_836 : P 836 := ⟨821, 3*5, pr_821, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_837 : P 837 := ⟨827, 2*5, pr_827, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_838 : P 838 := ⟨823, 3*5, pr_823, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_839 : P 839 := ⟨829, 2*5, pr_829, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_840 : P 840 := ⟨653, 11*17, pr_653, semi pr_11 pr_17 (by decide), by decide⟩
private theorem at_841 : P 841 := ⟨827, 2*7, pr_827, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_842 : P 842 := ⟨827, 3*5, pr_827, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_843 : P 843 := ⟨829, 2*7, pr_829, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_844 : P 844 := ⟨829, 3*5, pr_829, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_845 : P 845 := ⟨839, 2*3, pr_839, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_846 : P 846 := ⟨811, 5*7, pr_811, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_847 : P 847 := ⟨821, 2*13, pr_821, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_848 : P 848 := ⟨827, 3*7, pr_827, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_849 : P 849 := ⟨839, 2*5, pr_839, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_850 : P 850 := ⟨829, 3*7, pr_829, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_851 : P 851 := ⟨829, 2*11, pr_829, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_852 : P 852 := ⟨797, 5*11, pr_797, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_853 : P 853 := ⟨839, 2*7, pr_839, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_854 : P 854 := ⟨839, 3*5, pr_839, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_855 : P 855 := ⟨829, 2*13, pr_829, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_856 : P 856 := ⟨823, 3*11, pr_823, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_857 : P 857 := ⟨823, 2*17, pr_823, semi pr_2 pr_17 (by decide), by decide⟩
private theorem at_858 : P 858 := ⟨823, 5*7, pr_823, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_859 : P 859 := ⟨853, 2*3, pr_853, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_860 : P 860 := ⟨839, 3*7, pr_839, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_861 : P 861 := ⟨839, 2*11, pr_839, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_862 : P 862 := ⟨829, 3*11, pr_829, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_863 : P 863 := ⟨857, 2*3, pr_857, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_864 : P 864 := ⟨829, 5*7, pr_829, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_865 : P 865 := ⟨859, 2*3, pr_859, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_866 : P 866 := ⟨827, 3*13, pr_827, semi pr_3 pr_13 (by decide), by decide⟩
private theorem at_867 : P 867 := ⟨857, 2*5, pr_857, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_868 : P 868 := ⟨853, 3*5, pr_853, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_869 : P 869 := ⟨863, 2*3, pr_863, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_870 : P 870 := ⟨751, 7*17, pr_751, semi pr_7 pr_17 (by decide), by decide⟩
private theorem at_871 : P 871 := ⟨857, 2*7, pr_857, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_872 : P 872 := ⟨857, 3*5, pr_857, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_873 : P 873 := ⟨863, 2*5, pr_863, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_874 : P 874 := ⟨859, 3*5, pr_859, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_875 : P 875 := ⟨853, 2*11, pr_853, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_876 : P 876 := ⟨821, 5*11, pr_821, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_877 : P 877 := ⟨863, 2*7, pr_863, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_878 : P 878 := ⟨863, 3*5, pr_863, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_879 : P 879 := ⟨857, 2*11, pr_857, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_880 : P 880 := ⟨859, 3*7, pr_859, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_881 : P 881 := ⟨859, 2*11, pr_859, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_882 : P 882 := ⟨827, 5*11, pr_827, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_883 : P 883 := ⟨877, 2*3, pr_877, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_884 : P 884 := ⟨863, 3*7, pr_863, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_885 : P 885 := ⟨863, 2*11, pr_863, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_886 : P 886 := ⟨853, 3*11, pr_853, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_887 : P 887 := ⟨881, 2*3, pr_881, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_888 : P 888 := ⟨853, 5*7, pr_853, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_889 : P 889 := ⟨883, 2*3, pr_883, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_890 : P 890 := ⟨857, 3*11, pr_857, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_891 : P 891 := ⟨881, 2*5, pr_881, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_892 : P 892 := ⟨877, 3*5, pr_877, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_893 : P 893 := ⟨887, 2*3, pr_887, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_894 : P 894 := ⟨859, 5*7, pr_859, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_895 : P 895 := ⟨881, 2*7, pr_881, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_896 : P 896 := ⟨881, 3*5, pr_881, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_897 : P 897 := ⟨887, 2*5, pr_887, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_898 : P 898 := ⟨883, 3*5, pr_883, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_899 : P 899 := ⟨877, 2*11, pr_877, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_900 : P 900 := ⟨823, 7*11, pr_823, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_901 : P 901 := ⟨887, 2*7, pr_887, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_902 : P 902 := ⟨887, 3*5, pr_887, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_903 : P 903 := ⟨881, 2*11, pr_881, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_904 : P 904 := ⟨883, 3*7, pr_883, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_905 : P 905 := ⟨883, 2*11, pr_883, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_906 : P 906 := ⟨829, 7*11, pr_829, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_907 : P 907 := ⟨881, 2*13, pr_881, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_908 : P 908 := ⟨887, 3*7, pr_887, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_909 : P 909 := ⟨887, 2*11, pr_887, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_910 : P 910 := ⟨877, 3*11, pr_877, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_911 : P 911 := ⟨877, 2*17, pr_877, semi pr_2 pr_17 (by decide), by decide⟩
private theorem at_912 : P 912 := ⟨877, 5*7, pr_877, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_913 : P 913 := ⟨907, 2*3, pr_907, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_914 : P 914 := ⟨881, 3*11, pr_881, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_915 : P 915 := ⟨881, 2*17, pr_881, semi pr_2 pr_17 (by decide), by decide⟩
private theorem at_916 : P 916 := ⟨883, 3*11, pr_883, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_917 : P 917 := ⟨911, 2*3, pr_911, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_918 : P 918 := ⟨883, 5*7, pr_883, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_919 : P 919 := ⟨881, 2*19, pr_881, semi pr_2 pr_19 (by decide), by decide⟩
private theorem at_920 : P 920 := ⟨887, 3*11, pr_887, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_921 : P 921 := ⟨911, 2*5, pr_911, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_922 : P 922 := ⟨907, 3*5, pr_907, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_923 : P 923 := ⟨877, 2*23, pr_877, semi pr_2 pr_23 (by decide), by decide⟩
private theorem at_924 : P 924 := ⟨859, 5*13, pr_859, semi pr_5 pr_13 (by decide), by decide⟩
private theorem at_925 : P 925 := ⟨919, 2*3, pr_919, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_926 : P 926 := ⟨911, 3*5, pr_911, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_927 : P 927 := ⟨881, 2*23, pr_881, semi pr_2 pr_23 (by decide), by decide⟩
private theorem at_928 : P 928 := ⟨907, 3*7, pr_907, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_929 : P 929 := ⟨919, 2*5, pr_919, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_930 : P 930 := ⟨853, 7*11, pr_853, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_931 : P 931 := ⟨857, 2*37, pr_857, semi pr_2 pr_37 (by decide), by decide⟩
private theorem at_932 : P 932 := ⟨911, 3*7, pr_911, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_933 : P 933 := ⟨919, 2*7, pr_919, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_934 : P 934 := ⟨919, 3*5, pr_919, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_935 : P 935 := ⟨929, 2*3, pr_929, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_936 : P 936 := ⟨881, 5*11, pr_881, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_937 : P 937 := ⟨911, 2*13, pr_911, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_938 : P 938 := ⟨887, 3*17, pr_887, semi pr_3 pr_17 (by decide), by decide⟩
private theorem at_939 : P 939 := ⟨929, 2*5, pr_929, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_940 : P 940 := ⟨919, 3*7, pr_919, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_941 : P 941 := ⟨919, 2*11, pr_919, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_942 : P 942 := ⟨907, 5*7, pr_907, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_943 : P 943 := ⟨937, 2*3, pr_937, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_944 : P 944 := ⟨929, 3*5, pr_929, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_945 : P 945 := ⟨919, 2*13, pr_919, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_946 : P 946 := ⟨911, 5*7, pr_911, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_947 : P 947 := ⟨941, 2*3, pr_941, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_948 : P 948 := ⟨883, 5*13, pr_883, semi pr_5 pr_13 (by decide), by decide⟩
private theorem at_949 : P 949 := ⟨911, 2*19, pr_911, semi pr_2 pr_19 (by decide), by decide⟩
private theorem at_950 : P 950 := ⟨929, 3*7, pr_929, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_951 : P 951 := ⟨941, 2*5, pr_941, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_952 : P 952 := ⟨937, 3*5, pr_937, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_953 : P 953 := ⟨947, 2*3, pr_947, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_954 : P 954 := ⟨919, 5*7, pr_919, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_955 : P 955 := ⟨941, 2*7, pr_941, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_956 : P 956 := ⟨941, 3*5, pr_941, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_957 : P 957 := ⟨947, 2*5, pr_947, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_958 : P 958 := ⟨937, 3*7, pr_937, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_959 : P 959 := ⟨953, 2*3, pr_953, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_960 : P 960 := ⟨883, 7*11, pr_883, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_961 : P 961 := ⟨947, 2*7, pr_947, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_962 : P 962 := ⟨947, 3*5, pr_947, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_963 : P 963 := ⟨953, 2*5, pr_953, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_964 : P 964 := ⟨929, 5*7, pr_929, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_965 : P 965 := ⟨919, 2*23, pr_919, semi pr_2 pr_23 (by decide), by decide⟩
private theorem at_966 : P 966 := ⟨911, 5*11, pr_911, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_967 : P 967 := ⟨953, 2*7, pr_953, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_968 : P 968 := ⟨953, 3*5, pr_953, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_969 : P 969 := ⟨947, 2*11, pr_947, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_970 : P 970 := ⟨937, 3*11, pr_937, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_971 : P 971 := ⟨937, 2*17, pr_937, semi pr_2 pr_17 (by decide), by decide⟩
private theorem at_972 : P 972 := ⟨937, 5*7, pr_937, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_973 : P 973 := ⟨967, 2*3, pr_967, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_974 : P 974 := ⟨953, 3*7, pr_953, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_975 : P 975 := ⟨953, 2*11, pr_953, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_976 : P 976 := ⟨941, 5*7, pr_941, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_977 : P 977 := ⟨971, 2*3, pr_971, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_978 : P 978 := ⟨887, 7*13, pr_887, semi pr_7 pr_13 (by decide), by decide⟩
private theorem at_979 : P 979 := ⟨953, 2*13, pr_953, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_980 : P 980 := ⟨947, 3*11, pr_947, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_981 : P 981 := ⟨971, 2*5, pr_971, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_982 : P 982 := ⟨967, 3*5, pr_967, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_983 : P 983 := ⟨977, 2*3, pr_977, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_984 : P 984 := ⟨929, 5*11, pr_929, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_985 : P 985 := ⟨971, 2*7, pr_971, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_986 : P 986 := ⟨971, 3*5, pr_971, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_987 : P 987 := ⟨977, 2*5, pr_977, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_988 : P 988 := ⟨967, 3*7, pr_967, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_989 : P 989 := ⟨983, 2*3, pr_983, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_990 : P 990 := ⟨857, 7*19, pr_857, semi pr_7 pr_19 (by decide), by decide⟩
private theorem at_991 : P 991 := ⟨977, 2*7, pr_977, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_992 : P 992 := ⟨977, 3*5, pr_977, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_993 : P 993 := ⟨983, 2*5, pr_983, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_994 : P 994 := ⟨937, 3*19, pr_937, semi pr_3 pr_19 (by decide), by decide⟩
private theorem at_995 : P 995 := ⟨937, 2*29, pr_937, semi pr_2 pr_29 (by decide), by decide⟩
private theorem at_996 : P 996 := ⟨941, 5*11, pr_941, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_997 : P 997 := ⟨991, 2*3, pr_991, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_998 : P 998 := ⟨983, 3*5, pr_983, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_999 : P 999 := ⟨977, 2*11, pr_977, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_1000 : P 1000 := ⟨967, 3*11, pr_967, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_1001 : P 1001 := ⟨991, 2*5, pr_991, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1002 : P 1002 := ⟨967, 5*7, pr_967, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_1003 : P 1003 := ⟨997, 2*3, pr_997, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1004 : P 1004 := ⟨983, 3*7, pr_983, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_1005 : P 1005 := ⟨991, 2*7, pr_991, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_1006 : P 1006 := ⟨991, 3*5, pr_991, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1007 : P 1007 := ⟨997, 2*5, pr_997, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1008 : P 1008 := ⟨953, 5*11, pr_953, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_1009 : P 1009 := ⟨983, 2*13, pr_983, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_1010 : P 1010 := ⟨977, 3*11, pr_977, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_1011 : P 1011 := ⟨997, 2*7, pr_997, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_1012 : P 1012 := ⟨997, 3*5, pr_997, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1013 : P 1013 := ⟨991, 2*11, pr_991, semi pr_2 pr_11 (by decide), by decide⟩
private theorem at_1014 : P 1014 := ⟨937, 7*11, pr_937, semi pr_7 pr_11 (by decide), by decide⟩
private theorem at_1015 : P 1015 := ⟨1009, 2*3, pr_1009, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1016 : P 1016 := ⟨983, 3*11, pr_983, semi pr_3 pr_11 (by decide), by decide⟩
private theorem at_1017 : P 1017 := ⟨991, 2*13, pr_991, semi pr_2 pr_13 (by decide), by decide⟩
private theorem at_1018 : P 1018 := ⟨997, 3*7, pr_997, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_1019 : P 1019 := ⟨1013, 2*3, pr_1013, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1020 : P 1020 := ⟨929, 7*13, pr_929, semi pr_7 pr_13 (by decide), by decide⟩
private theorem at_1021 : P 1021 := ⟨983, 2*19, pr_983, semi pr_2 pr_19 (by decide), by decide⟩
private theorem at_1022 : P 1022 := ⟨983, 3*13, pr_983, semi pr_3 pr_13 (by decide), by decide⟩
private theorem at_1023 : P 1023 := ⟨1013, 2*5, pr_1013, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1024 : P 1024 := ⟨1009, 3*5, pr_1009, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1025 : P 1025 := ⟨1019, 2*3, pr_1019, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1026 : P 1026 := ⟨991, 5*7, pr_991, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_1027 : P 1027 := ⟨1021, 2*3, pr_1021, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1028 : P 1028 := ⟨1013, 3*5, pr_1013, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1029 : P 1029 := ⟨1019, 2*5, pr_1019, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1030 : P 1030 := ⟨1009, 3*7, pr_1009, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_1031 : P 1031 := ⟨1021, 2*5, pr_1021, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1032 : P 1032 := ⟨997, 5*7, pr_997, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_1033 : P 1033 := ⟨1019, 2*7, pr_1019, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_1034 : P 1034 := ⟨1019, 3*5, pr_1019, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1035 : P 1035 := ⟨1021, 2*7, pr_1021, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_1036 : P 1036 := ⟨1021, 3*5, pr_1021, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1037 : P 1037 := ⟨1031, 2*3, pr_1031, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1038 : P 1038 := ⟨983, 5*11, pr_983, semi pr_5 pr_11 (by decide), by decide⟩
private theorem at_1039 : P 1039 := ⟨1033, 2*3, pr_1033, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1040 : P 1040 := ⟨1019, 3*7, pr_1019, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_1041 : P 1041 := ⟨1031, 2*5, pr_1031, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1042 : P 1042 := ⟨1021, 3*7, pr_1021, semi pr_3 pr_7 (by decide), by decide⟩
private theorem at_1043 : P 1043 := ⟨1033, 2*5, pr_1033, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1044 : P 1044 := ⟨1009, 5*7, pr_1009, semi pr_5 pr_7 (by decide), by decide⟩
private theorem at_1045 : P 1045 := ⟨1039, 2*3, pr_1039, semi pr_2 pr_3 (by decide), by decide⟩
private theorem at_1046 : P 1046 := ⟨1031, 3*5, pr_1031, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1047 : P 1047 := ⟨1033, 2*7, pr_1033, semi pr_2 pr_7 (by decide), by decide⟩
private theorem at_1048 : P 1048 := ⟨1033, 3*5, pr_1033, semi pr_3 pr_5 (by decide), by decide⟩
private theorem at_1049 : P 1049 := ⟨1039, 2*5, pr_1039, semi pr_2 pr_5 (by decide), by decide⟩
private theorem at_1050 : P 1050 := ⟨907, 11*13, pr_907, semi pr_11 pr_13 (by decide), by decide⟩

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 20) : P (751 + v.val) := by
  fin_cases v
  · exact at_751
  · exact at_752
  · exact at_753
  · exact at_754
  · exact at_755
  · exact at_756
  · exact at_757
  · exact at_758
  · exact at_759
  · exact at_760
  · exact at_761
  · exact at_762
  · exact at_763
  · exact at_764
  · exact at_765
  · exact at_766
  · exact at_767
  · exact at_768
  · exact at_769
  · exact at_770

set_option maxRecDepth 1000000 in
private theorem block_20 (v : Fin 20) : P (771 + v.val) := by
  fin_cases v
  · exact at_771
  · exact at_772
  · exact at_773
  · exact at_774
  · exact at_775
  · exact at_776
  · exact at_777
  · exact at_778
  · exact at_779
  · exact at_780
  · exact at_781
  · exact at_782
  · exact at_783
  · exact at_784
  · exact at_785
  · exact at_786
  · exact at_787
  · exact at_788
  · exact at_789
  · exact at_790

set_option maxRecDepth 1000000 in
private theorem block_40 (v : Fin 20) : P (791 + v.val) := by
  fin_cases v
  · exact at_791
  · exact at_792
  · exact at_793
  · exact at_794
  · exact at_795
  · exact at_796
  · exact at_797
  · exact at_798
  · exact at_799
  · exact at_800
  · exact at_801
  · exact at_802
  · exact at_803
  · exact at_804
  · exact at_805
  · exact at_806
  · exact at_807
  · exact at_808
  · exact at_809
  · exact at_810

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 20) : P (811 + v.val) := by
  fin_cases v
  · exact at_811
  · exact at_812
  · exact at_813
  · exact at_814
  · exact at_815
  · exact at_816
  · exact at_817
  · exact at_818
  · exact at_819
  · exact at_820
  · exact at_821
  · exact at_822
  · exact at_823
  · exact at_824
  · exact at_825
  · exact at_826
  · exact at_827
  · exact at_828
  · exact at_829
  · exact at_830

set_option maxRecDepth 1000000 in
private theorem block_80 (v : Fin 20) : P (831 + v.val) := by
  fin_cases v
  · exact at_831
  · exact at_832
  · exact at_833
  · exact at_834
  · exact at_835
  · exact at_836
  · exact at_837
  · exact at_838
  · exact at_839
  · exact at_840
  · exact at_841
  · exact at_842
  · exact at_843
  · exact at_844
  · exact at_845
  · exact at_846
  · exact at_847
  · exact at_848
  · exact at_849
  · exact at_850

set_option maxRecDepth 1000000 in
private theorem block_100 (v : Fin 20) : P (851 + v.val) := by
  fin_cases v
  · exact at_851
  · exact at_852
  · exact at_853
  · exact at_854
  · exact at_855
  · exact at_856
  · exact at_857
  · exact at_858
  · exact at_859
  · exact at_860
  · exact at_861
  · exact at_862
  · exact at_863
  · exact at_864
  · exact at_865
  · exact at_866
  · exact at_867
  · exact at_868
  · exact at_869
  · exact at_870

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 20) : P (871 + v.val) := by
  fin_cases v
  · exact at_871
  · exact at_872
  · exact at_873
  · exact at_874
  · exact at_875
  · exact at_876
  · exact at_877
  · exact at_878
  · exact at_879
  · exact at_880
  · exact at_881
  · exact at_882
  · exact at_883
  · exact at_884
  · exact at_885
  · exact at_886
  · exact at_887
  · exact at_888
  · exact at_889
  · exact at_890

set_option maxRecDepth 1000000 in
private theorem block_140 (v : Fin 20) : P (891 + v.val) := by
  fin_cases v
  · exact at_891
  · exact at_892
  · exact at_893
  · exact at_894
  · exact at_895
  · exact at_896
  · exact at_897
  · exact at_898
  · exact at_899
  · exact at_900
  · exact at_901
  · exact at_902
  · exact at_903
  · exact at_904
  · exact at_905
  · exact at_906
  · exact at_907
  · exact at_908
  · exact at_909
  · exact at_910

set_option maxRecDepth 1000000 in
private theorem block_160 (v : Fin 20) : P (911 + v.val) := by
  fin_cases v
  · exact at_911
  · exact at_912
  · exact at_913
  · exact at_914
  · exact at_915
  · exact at_916
  · exact at_917
  · exact at_918
  · exact at_919
  · exact at_920
  · exact at_921
  · exact at_922
  · exact at_923
  · exact at_924
  · exact at_925
  · exact at_926
  · exact at_927
  · exact at_928
  · exact at_929
  · exact at_930

set_option maxRecDepth 1000000 in
private theorem block_180 (v : Fin 20) : P (931 + v.val) := by
  fin_cases v
  · exact at_931
  · exact at_932
  · exact at_933
  · exact at_934
  · exact at_935
  · exact at_936
  · exact at_937
  · exact at_938
  · exact at_939
  · exact at_940
  · exact at_941
  · exact at_942
  · exact at_943
  · exact at_944
  · exact at_945
  · exact at_946
  · exact at_947
  · exact at_948
  · exact at_949
  · exact at_950

set_option maxRecDepth 1000000 in
private theorem block_200 (v : Fin 20) : P (951 + v.val) := by
  fin_cases v
  · exact at_951
  · exact at_952
  · exact at_953
  · exact at_954
  · exact at_955
  · exact at_956
  · exact at_957
  · exact at_958
  · exact at_959
  · exact at_960
  · exact at_961
  · exact at_962
  · exact at_963
  · exact at_964
  · exact at_965
  · exact at_966
  · exact at_967
  · exact at_968
  · exact at_969
  · exact at_970

set_option maxRecDepth 1000000 in
private theorem block_220 (v : Fin 20) : P (971 + v.val) := by
  fin_cases v
  · exact at_971
  · exact at_972
  · exact at_973
  · exact at_974
  · exact at_975
  · exact at_976
  · exact at_977
  · exact at_978
  · exact at_979
  · exact at_980
  · exact at_981
  · exact at_982
  · exact at_983
  · exact at_984
  · exact at_985
  · exact at_986
  · exact at_987
  · exact at_988
  · exact at_989
  · exact at_990

set_option maxRecDepth 1000000 in
private theorem block_240 (v : Fin 20) : P (991 + v.val) := by
  fin_cases v
  · exact at_991
  · exact at_992
  · exact at_993
  · exact at_994
  · exact at_995
  · exact at_996
  · exact at_997
  · exact at_998
  · exact at_999
  · exact at_1000
  · exact at_1001
  · exact at_1002
  · exact at_1003
  · exact at_1004
  · exact at_1005
  · exact at_1006
  · exact at_1007
  · exact at_1008
  · exact at_1009
  · exact at_1010

set_option maxRecDepth 1000000 in
private theorem block_260 (v : Fin 20) : P (1011 + v.val) := by
  fin_cases v
  · exact at_1011
  · exact at_1012
  · exact at_1013
  · exact at_1014
  · exact at_1015
  · exact at_1016
  · exact at_1017
  · exact at_1018
  · exact at_1019
  · exact at_1020
  · exact at_1021
  · exact at_1022
  · exact at_1023
  · exact at_1024
  · exact at_1025
  · exact at_1026
  · exact at_1027
  · exact at_1028
  · exact at_1029
  · exact at_1030

set_option maxRecDepth 1000000 in
private theorem block_280 (v : Fin 20) : P (1031 + v.val) := by
  fin_cases v
  · exact at_1031
  · exact at_1032
  · exact at_1033
  · exact at_1034
  · exact at_1035
  · exact at_1036
  · exact at_1037
  · exact at_1038
  · exact at_1039
  · exact at_1040
  · exact at_1041
  · exact at_1042
  · exact at_1043
  · exact at_1044
  · exact at_1045
  · exact at_1046
  · exact at_1047
  · exact at_1048
  · exact at_1049
  · exact at_1050

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _
  let i := n - 751
  by_cases h20 : i < 20
  · have hlo : 0 ≤ i := by omega
    let v : Fin 20 := ⟨i-0, by omega⟩
    have he : 751 + v.val = n := by
      change 751 + (i - 0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h40 : i < 40
  · have hlo : 20 ≤ i := by omega
    let v : Fin 20 := ⟨i-20, by omega⟩
    have he : 771 + v.val = n := by
      change 771 + (i - 20) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_20 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 40 ≤ i := by omega
    let v : Fin 20 := ⟨i-40, by omega⟩
    have he : 791 + v.val = n := by
      change 791 + (i - 40) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_40 v
    exact hp
  by_cases h80 : i < 80
  · have hlo : 60 ≤ i := by omega
    let v : Fin 20 := ⟨i-60, by omega⟩
    have he : 811 + v.val = n := by
      change 811 + (i - 60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h100 : i < 100
  · have hlo : 80 ≤ i := by omega
    let v : Fin 20 := ⟨i-80, by omega⟩
    have he : 831 + v.val = n := by
      change 831 + (i - 80) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_80 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 100 ≤ i := by omega
    let v : Fin 20 := ⟨i-100, by omega⟩
    have he : 851 + v.val = n := by
      change 851 + (i - 100) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_100 v
    exact hp
  by_cases h140 : i < 140
  · have hlo : 120 ≤ i := by omega
    let v : Fin 20 := ⟨i-120, by omega⟩
    have he : 871 + v.val = n := by
      change 871 + (i - 120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h160 : i < 160
  · have hlo : 140 ≤ i := by omega
    let v : Fin 20 := ⟨i-140, by omega⟩
    have he : 891 + v.val = n := by
      change 891 + (i - 140) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_140 v
    exact hp
  by_cases h180 : i < 180
  · have hlo : 160 ≤ i := by omega
    let v : Fin 20 := ⟨i-160, by omega⟩
    have he : 911 + v.val = n := by
      change 911 + (i - 160) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_160 v
    exact hp
  by_cases h200 : i < 200
  · have hlo : 180 ≤ i := by omega
    let v : Fin 20 := ⟨i-180, by omega⟩
    have he : 931 + v.val = n := by
      change 931 + (i - 180) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_180 v
    exact hp
  by_cases h220 : i < 220
  · have hlo : 200 ≤ i := by omega
    let v : Fin 20 := ⟨i-200, by omega⟩
    have he : 951 + v.val = n := by
      change 951 + (i - 200) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_200 v
    exact hp
  by_cases h240 : i < 240
  · have hlo : 220 ≤ i := by omega
    let v : Fin 20 := ⟨i-220, by omega⟩
    have he : 971 + v.val = n := by
      change 971 + (i - 220) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_220 v
    exact hp
  by_cases h260 : i < 260
  · have hlo : 240 ≤ i := by omega
    let v : Fin 20 := ⟨i-240, by omega⟩
    have he : 991 + v.val = n := by
      change 991 + (i - 240) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_240 v
    exact hp
  by_cases h280 : i < 280
  · have hlo : 260 ≤ i := by omega
    let v : Fin 20 := ⟨i-260, by omega⟩
    have he : 1011 + v.val = n := by
      change 1011 + (i - 260) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_260 v
    exact hp
  by_cases h300 : i < 300
  · have hlo : 280 ≤ i := by omega
    let v : Fin 20 := ⟨i-280, by omega⟩
    have he : 1031 + v.val = n := by
      change 1031 + (i - 280) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_280 v
    exact hp
  · exfalso; dsimp only [i] at *; omega

end Cert282192

theorem OMA.solution : OMA.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1.H1 := Cert282192.proof
