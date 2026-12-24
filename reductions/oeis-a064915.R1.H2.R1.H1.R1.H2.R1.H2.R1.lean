import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Every m with 800 < m ≤ 950 satisfies the leftover claim H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1, by explicit witnesses.
  The leftover is every m > 950.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_801 (hd : (¬ 3 ∣ 801)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 801 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_802 (hd : (¬ 3 ∣ 802)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 802 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_803 (hd : (¬ 3 ∣ 803)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 803 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_804 (hd : (¬ 3 ∣ 804)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 804 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_805 (hd : (¬ 3 ∣ 805)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 805 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_806 (hd : (¬ 3 ∣ 806)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 806 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_807 (hd : (¬ 3 ∣ 807)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 807 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_808 (hd : (¬ 3 ∣ 808)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 808 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_809 (hd : (¬ 3 ∣ 809)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 809 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_810 (hd : (¬ 3 ∣ 810)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 810 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_811 (hd : (¬ 3 ∣ 811)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 811 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_812 (hd : (¬ 3 ∣ 812)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 812 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_813 (hd : (¬ 3 ∣ 813)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 813 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_814 (hd : (¬ 3 ∣ 814)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 814 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_815 (hd : (¬ 3 ∣ 815)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 815 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_816 (hd : (¬ 3 ∣ 816)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 816 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_817 (hd : (¬ 3 ∣ 817)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 817 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_818 (hd : (¬ 3 ∣ 818)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 818 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_819 (hd : (¬ 3 ∣ 819)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 819 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_820 (hd : (¬ 3 ∣ 820)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 820 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_821 (hd : (¬ 3 ∣ 821)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 821 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_822 (hd : (¬ 3 ∣ 822)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 822 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_823 (hd : (¬ 3 ∣ 823)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 823 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_824 (hd : (¬ 3 ∣ 824)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 824 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_825 (hd : (¬ 3 ∣ 825)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 825 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_826 (hd : (¬ 3 ∣ 826)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 826 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_827 (hd : (¬ 3 ∣ 827)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 827 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_828 (hd : (¬ 3 ∣ 828)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 828 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_829 (hd : (¬ 3 ∣ 829)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 829 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_830 (hd : (¬ 3 ∣ 830)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 830 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_831 (hd : (¬ 3 ∣ 831)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 831 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_832 (hd : (¬ 3 ∣ 832)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 832 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_833 (hd : (¬ 3 ∣ 833)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 833 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_834 (hd : (¬ 3 ∣ 834)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 834 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_835 (hd : (¬ 3 ∣ 835)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 835 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_836 (hd : (¬ 3 ∣ 836)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 836 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_837 (hd : (¬ 3 ∣ 837)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 837 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_838 (hd : (¬ 3 ∣ 838)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 838 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_839 (hd : (¬ 3 ∣ 839)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 839 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_840 (hd : (¬ 3 ∣ 840)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 840 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_841 (hd : (¬ 3 ∣ 841)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 841 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_842 (hd : (¬ 3 ∣ 842)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 842 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_843 (hd : (¬ 3 ∣ 843)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 843 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_844 (hd : (¬ 3 ∣ 844)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 844 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_845 (hd : (¬ 3 ∣ 845)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 845 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_846 (hd : (¬ 3 ∣ 846)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 846 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_847 (hd : (¬ 3 ∣ 847)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 847 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_848 (hd : (¬ 3 ∣ 848)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 848 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_849 (hd : (¬ 3 ∣ 849)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 849 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_850 (hd : (¬ 3 ∣ 850)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 850 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_851 (hd : (¬ 3 ∣ 851)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 851 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_852 (hd : (¬ 3 ∣ 852)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 852 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_853 (hd : (¬ 3 ∣ 853)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 853 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_854 (hd : (¬ 3 ∣ 854)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 854 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_855 (hd : (¬ 3 ∣ 855)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 855 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_856 (hd : (¬ 3 ∣ 856)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 856 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_857 (hd : (¬ 3 ∣ 857)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 857 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_858 (hd : (¬ 3 ∣ 858)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 858 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_859 (hd : (¬ 3 ∣ 859)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 859 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_860 (hd : (¬ 3 ∣ 860)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 860 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_861 (hd : (¬ 3 ∣ 861)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 861 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_862 (hd : (¬ 3 ∣ 862)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 862 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_863 (hd : (¬ 3 ∣ 863)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 863 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_864 (hd : (¬ 3 ∣ 864)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 864 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_865 (hd : (¬ 3 ∣ 865)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 865 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_866 (hd : (¬ 3 ∣ 866)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 866 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_867 (hd : (¬ 3 ∣ 867)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 867 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_868 (hd : (¬ 3 ∣ 868)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 868 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_869 (hd : (¬ 3 ∣ 869)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 869 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_870 (hd : (¬ 3 ∣ 870)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 870 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_871 (hd : (¬ 3 ∣ 871)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 871 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_872 (hd : (¬ 3 ∣ 872)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 872 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_873 (hd : (¬ 3 ∣ 873)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 873 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_874 (hd : (¬ 3 ∣ 874)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 874 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_875 (hd : (¬ 3 ∣ 875)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 875 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_876 (hd : (¬ 3 ∣ 876)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 876 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_877 (hd : (¬ 3 ∣ 877)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 877 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_878 (hd : (¬ 3 ∣ 878)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 878 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_879 (hd : (¬ 3 ∣ 879)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 879 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_880 (hd : (¬ 3 ∣ 880)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 880 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_881 (hd : (¬ 3 ∣ 881)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 881 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_882 (hd : (¬ 3 ∣ 882)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 882 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_883 (hd : (¬ 3 ∣ 883)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 883 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_884 (hd : (¬ 3 ∣ 884)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 884 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_885 (hd : (¬ 3 ∣ 885)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 885 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_886 (hd : (¬ 3 ∣ 886)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 886 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_887 (hd : (¬ 3 ∣ 887)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 887 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_888 (hd : (¬ 3 ∣ 888)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 888 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_889 (hd : (¬ 3 ∣ 889)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 889 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_890 (hd : (¬ 3 ∣ 890)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 890 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_891 (hd : (¬ 3 ∣ 891)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 891 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_892 (hd : (¬ 3 ∣ 892)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 892 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_893 (hd : (¬ 3 ∣ 893)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 893 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_894 (hd : (¬ 3 ∣ 894)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 894 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_895 (hd : (¬ 3 ∣ 895)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 895 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_896 (hd : (¬ 3 ∣ 896)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 896 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_897 (hd : (¬ 3 ∣ 897)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 897 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_898 (hd : (¬ 3 ∣ 898)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 898 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_899 (hd : (¬ 3 ∣ 899)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 899 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_900 (hd : (¬ 3 ∣ 900)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 900 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_901 (hd : (¬ 3 ∣ 901)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 901 - q * 9).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_902 (hd : (¬ 3 ∣ 902)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 902 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_903 (hd : (¬ 3 ∣ 903)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 903 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_904 (hd : (¬ 3 ∣ 904)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 904 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_905 (hd : (¬ 3 ∣ 905)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 905 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_906 (hd : (¬ 3 ∣ 906)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 906 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_907 (hd : (¬ 3 ∣ 907)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 907 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_908 (hd : (¬ 3 ∣ 908)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 908 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_909 (hd : (¬ 3 ∣ 909)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 909 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_910 (hd : (¬ 3 ∣ 910)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 910 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_911 (hd : (¬ 3 ∣ 911)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 911 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_912 (hd : (¬ 3 ∣ 912)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 912 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_913 (hd : (¬ 3 ∣ 913)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 913 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_914 (hd : (¬ 3 ∣ 914)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 914 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_915 (hd : (¬ 3 ∣ 915)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 915 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_916 (hd : (¬ 3 ∣ 916)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 916 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_917 (hd : (¬ 3 ∣ 917)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 917 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_918 (hd : (¬ 3 ∣ 918)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 918 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_919 (hd : (¬ 3 ∣ 919)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 919 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_920 (hd : (¬ 3 ∣ 920)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 920 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_921 (hd : (¬ 3 ∣ 921)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 921 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_922 (hd : (¬ 3 ∣ 922)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 922 - q * 9).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_923 (hd : (¬ 3 ∣ 923)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 923 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_924 (hd : (¬ 3 ∣ 924)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 924 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_925 (hd : (¬ 3 ∣ 925)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 925 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_926 (hd : (¬ 3 ∣ 926)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 926 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_927 (hd : (¬ 3 ∣ 927)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 927 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_928 (hd : (¬ 3 ∣ 928)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 928 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_929 (hd : (¬ 3 ∣ 929)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 929 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_930 (hd : (¬ 3 ∣ 930)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 930 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_931 (hd : (¬ 3 ∣ 931)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 931 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_932 (hd : (¬ 3 ∣ 932)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 932 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_933 (hd : (¬ 3 ∣ 933)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 933 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_934 (hd : (¬ 3 ∣ 934)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 934 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_935 (hd : (¬ 3 ∣ 935)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 935 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_936 (hd : (¬ 3 ∣ 936)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 936 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_937 (hd : (¬ 3 ∣ 937)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 937 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_938 (hd : (¬ 3 ∣ 938)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 938 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_939 (hd : (¬ 3 ∣ 939)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 939 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_940 (hd : (¬ 3 ∣ 940)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 940 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_941 (hd : (¬ 3 ∣ 941)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 941 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_942 (hd : (¬ 3 ∣ 942)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 942 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_943 (hd : (¬ 3 ∣ 943)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 943 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_944 (hd : (¬ 3 ∣ 944)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 944 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_945 (hd : (¬ 3 ∣ 945)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 945 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_946 (hd : (¬ 3 ∣ 946)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 946 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_947 (hd : (¬ 3 ∣ 947)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 947 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_948 (hd : (¬ 3 ∣ 948)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 948 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_949 (hd : (¬ 3 ∣ 949)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 949 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_950 (hd : (¬ 3 ∣ 950)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 950 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_block_801_820 (m : ℕ) (hlo : 801 ≤ m) (hhi : m ≤ 820) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_801 hd
  · exact exists_802 hd
  · exact exists_803 hd
  · exact exists_804 hd
  · exact exists_805 hd
  · exact exists_806 hd
  · exact exists_807 hd
  · exact exists_808 hd
  · exact exists_809 hd
  · exact exists_810 hd
  · exact exists_811 hd
  · exact exists_812 hd
  · exact exists_813 hd
  · exact exists_814 hd
  · exact exists_815 hd
  · exact exists_816 hd
  · exact exists_817 hd
  · exact exists_818 hd
  · exact exists_819 hd
  · exact exists_820 hd
private theorem exists_block_821_840 (m : ℕ) (hlo : 821 ≤ m) (hhi : m ≤ 840) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_821 hd
  · exact exists_822 hd
  · exact exists_823 hd
  · exact exists_824 hd
  · exact exists_825 hd
  · exact exists_826 hd
  · exact exists_827 hd
  · exact exists_828 hd
  · exact exists_829 hd
  · exact exists_830 hd
  · exact exists_831 hd
  · exact exists_832 hd
  · exact exists_833 hd
  · exact exists_834 hd
  · exact exists_835 hd
  · exact exists_836 hd
  · exact exists_837 hd
  · exact exists_838 hd
  · exact exists_839 hd
  · exact exists_840 hd
private theorem exists_block_841_860 (m : ℕ) (hlo : 841 ≤ m) (hhi : m ≤ 860) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_841 hd
  · exact exists_842 hd
  · exact exists_843 hd
  · exact exists_844 hd
  · exact exists_845 hd
  · exact exists_846 hd
  · exact exists_847 hd
  · exact exists_848 hd
  · exact exists_849 hd
  · exact exists_850 hd
  · exact exists_851 hd
  · exact exists_852 hd
  · exact exists_853 hd
  · exact exists_854 hd
  · exact exists_855 hd
  · exact exists_856 hd
  · exact exists_857 hd
  · exact exists_858 hd
  · exact exists_859 hd
  · exact exists_860 hd
private theorem exists_block_861_880 (m : ℕ) (hlo : 861 ≤ m) (hhi : m ≤ 880) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_861 hd
  · exact exists_862 hd
  · exact exists_863 hd
  · exact exists_864 hd
  · exact exists_865 hd
  · exact exists_866 hd
  · exact exists_867 hd
  · exact exists_868 hd
  · exact exists_869 hd
  · exact exists_870 hd
  · exact exists_871 hd
  · exact exists_872 hd
  · exact exists_873 hd
  · exact exists_874 hd
  · exact exists_875 hd
  · exact exists_876 hd
  · exact exists_877 hd
  · exact exists_878 hd
  · exact exists_879 hd
  · exact exists_880 hd
private theorem exists_block_881_900 (m : ℕ) (hlo : 881 ≤ m) (hhi : m ≤ 900) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_881 hd
  · exact exists_882 hd
  · exact exists_883 hd
  · exact exists_884 hd
  · exact exists_885 hd
  · exact exists_886 hd
  · exact exists_887 hd
  · exact exists_888 hd
  · exact exists_889 hd
  · exact exists_890 hd
  · exact exists_891 hd
  · exact exists_892 hd
  · exact exists_893 hd
  · exact exists_894 hd
  · exact exists_895 hd
  · exact exists_896 hd
  · exact exists_897 hd
  · exact exists_898 hd
  · exact exists_899 hd
  · exact exists_900 hd
private theorem exists_block_901_920 (m : ℕ) (hlo : 901 ≤ m) (hhi : m ≤ 920) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_901 hd
  · exact exists_902 hd
  · exact exists_903 hd
  · exact exists_904 hd
  · exact exists_905 hd
  · exact exists_906 hd
  · exact exists_907 hd
  · exact exists_908 hd
  · exact exists_909 hd
  · exact exists_910 hd
  · exact exists_911 hd
  · exact exists_912 hd
  · exact exists_913 hd
  · exact exists_914 hd
  · exact exists_915 hd
  · exact exists_916 hd
  · exact exists_917 hd
  · exact exists_918 hd
  · exact exists_919 hd
  · exact exists_920 hd
private theorem exists_block_921_940 (m : ℕ) (hlo : 921 ≤ m) (hhi : m ≤ 940) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_921 hd
  · exact exists_922 hd
  · exact exists_923 hd
  · exact exists_924 hd
  · exact exists_925 hd
  · exact exists_926 hd
  · exact exists_927 hd
  · exact exists_928 hd
  · exact exists_929 hd
  · exact exists_930 hd
  · exact exists_931 hd
  · exact exists_932 hd
  · exact exists_933 hd
  · exact exists_934 hd
  · exact exists_935 hd
  · exact exists_936 hd
  · exact exists_937 hd
  · exact exists_938 hd
  · exact exists_939 hd
  · exact exists_940 hd
private theorem exists_block_941_950 (m : ℕ) (hlo : 941 ≤ m) (hhi : m ≤ 950) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_941 hd
  · exact exists_942 hd
  · exact exists_943 hd
  · exact exists_944 hd
  · exact exists_945 hd
  · exact exists_946 hd
  · exact exists_947 hd
  · exact exists_948 hd
  · exact exists_949 hd
  · exact exists_950 hd

private theorem exists_of_range (m : ℕ) (hn : 800 < m) (hN : m ≤ 950) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 821 with h821 | h821
  · exact exists_block_801_820 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h821) hd
  rcases Nat.lt_or_ge m 841 with h841 | h841
  · exact exists_block_821_840 m h821 (Nat.lt_succ_iff.mp h841) hd
  rcases Nat.lt_or_ge m 861 with h861 | h861
  · exact exists_block_841_860 m h841 (Nat.lt_succ_iff.mp h861) hd
  rcases Nat.lt_or_ge m 881 with h881 | h881
  · exact exists_block_861_880 m h861 (Nat.lt_succ_iff.mp h881) hd
  rcases Nat.lt_or_ge m 901 with h901 | h901
  · exact exists_block_881_900 m h881 (Nat.lt_succ_iff.mp h901) hd
  rcases Nat.lt_or_ge m 921 with h921 | h921
  · exact exists_block_901_920 m h901 (Nat.lt_succ_iff.mp h921) hd
  rcases Nat.lt_or_ge m 941 with h941 | h941
  · exact exists_block_921_940 m h921 (Nat.lt_succ_iff.mp h941) hd
  exact exists_block_941_950 m h941 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 800 < m → m ≤ 950 → (¬ 3 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop :=
  ∀ m : ℕ, 950 < m → (¬ 3 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hn hd
  rcases Nat.lt_or_ge 950 m with h | h
  · exact h2 m h hd
  · exact h1 m hn h hd

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1
