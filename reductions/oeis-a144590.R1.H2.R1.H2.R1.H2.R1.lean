import OMAReductions.R_oeis_a144590_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144590.R1.H2.R1.H2.R1 at p = 1000 (cases in [801, 1000]). -/

namespace OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (hp : Nat.Prime 801) (h1 : ¬ (801 - 2).Prime) (h2 : ¬ (801 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 801 :=
  by exact absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime 802) (h1 : ¬ (802 - 2).Prime) (h2 : ¬ (802 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 802 :=
  by exact absurd hp (by norm_num)
private theorem exists_803 (hp : Nat.Prime 803) (h1 : ¬ (803 - 2).Prime) (h2 : ¬ (803 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 803 :=
  by exact absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime 804) (h1 : ¬ (804 - 2).Prime) (h2 : ¬ (804 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 804 :=
  by exact absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime 805) (h1 : ¬ (805 - 2).Prime) (h2 : ¬ (805 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 805 :=
  by exact absurd hp (by norm_num)
private theorem exists_806 (hp : Nat.Prime 806) (h1 : ¬ (806 - 2).Prime) (h2 : ¬ (806 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 806 :=
  by exact absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime 807) (h1 : ¬ (807 - 2).Prime) (h2 : ¬ (807 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 807 :=
  by exact absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime 808) (h1 : ¬ (808 - 2).Prime) (h2 : ¬ (808 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 808 :=
  by exact absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime 809) (h1 : ¬ (809 - 2).Prime) (h2 : ¬ (809 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 809 :=
  ⟨797, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hp : Nat.Prime 810) (h1 : ¬ (810 - 2).Prime) (h2 : ¬ (810 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 810 :=
  by exact absurd hp (by norm_num)
private theorem exists_811 (hp : Nat.Prime 811) (h1 : ¬ (811 - 2).Prime) (h2 : ¬ (811 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 811 :=
  by exact absurd (by norm_num : Nat.Prime 809) h1
private theorem exists_812 (hp : Nat.Prime 812) (h1 : ¬ (812 - 2).Prime) (h2 : ¬ (812 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 812 :=
  by exact absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime 813) (h1 : ¬ (813 - 2).Prime) (h2 : ¬ (813 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 813 :=
  by exact absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime 814) (h1 : ¬ (814 - 2).Prime) (h2 : ¬ (814 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 814 :=
  by exact absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime 815) (h1 : ¬ (815 - 2).Prime) (h2 : ¬ (815 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 815 :=
  by exact absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime 816) (h1 : ¬ (816 - 2).Prime) (h2 : ¬ (816 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 816 :=
  by exact absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime 817) (h1 : ¬ (817 - 2).Prime) (h2 : ¬ (817 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 817 :=
  by exact absurd hp (by norm_num)
private theorem exists_818 (hp : Nat.Prime 818) (h1 : ¬ (818 - 2).Prime) (h2 : ¬ (818 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 818 :=
  by exact absurd hp (by norm_num)
private theorem exists_819 (hp : Nat.Prime 819) (h1 : ¬ (819 - 2).Prime) (h2 : ¬ (819 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 819 :=
  by exact absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime 820) (h1 : ¬ (820 - 2).Prime) (h2 : ¬ (820 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 820 :=
  by exact absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime 821) (h1 : ¬ (821 - 2).Prime) (h2 : ¬ (821 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 821 :=
  ⟨809, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hp : Nat.Prime 822) (h1 : ¬ (822 - 2).Prime) (h2 : ¬ (822 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 822 :=
  by exact absurd hp (by norm_num)
private theorem exists_823 (hp : Nat.Prime 823) (h1 : ¬ (823 - 2).Prime) (h2 : ¬ (823 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 823 :=
  by exact absurd (by norm_num : Nat.Prime 821) h1
private theorem exists_824 (hp : Nat.Prime 824) (h1 : ¬ (824 - 2).Prime) (h2 : ¬ (824 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 824 :=
  by exact absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime 825) (h1 : ¬ (825 - 2).Prime) (h2 : ¬ (825 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 825 :=
  by exact absurd hp (by norm_num)
private theorem exists_826 (hp : Nat.Prime 826) (h1 : ¬ (826 - 2).Prime) (h2 : ¬ (826 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 826 :=
  by exact absurd hp (by norm_num)
private theorem exists_827 (hp : Nat.Prime 827) (h1 : ¬ (827 - 2).Prime) (h2 : ¬ (827 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 827 :=
  by exact absurd (by norm_num : Nat.Prime 821) h2
private theorem exists_828 (hp : Nat.Prime 828) (h1 : ¬ (828 - 2).Prime) (h2 : ¬ (828 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 828 :=
  by exact absurd hp (by norm_num)
private theorem exists_829 (hp : Nat.Prime 829) (h1 : ¬ (829 - 2).Prime) (h2 : ¬ (829 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 829 :=
  by exact absurd (by norm_num : Nat.Prime 827) h1
private theorem exists_830 (hp : Nat.Prime 830) (h1 : ¬ (830 - 2).Prime) (h2 : ¬ (830 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 830 :=
  by exact absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) (h1 : ¬ (831 - 2).Prime) (h2 : ¬ (831 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 831 :=
  by exact absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) (h1 : ¬ (832 - 2).Prime) (h2 : ¬ (832 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 832 :=
  by exact absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) (h1 : ¬ (833 - 2).Prime) (h2 : ¬ (833 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 833 :=
  by exact absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) (h1 : ¬ (834 - 2).Prime) (h2 : ¬ (834 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 834 :=
  by exact absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) (h1 : ¬ (835 - 2).Prime) (h2 : ¬ (835 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 835 :=
  by exact absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) (h1 : ¬ (836 - 2).Prime) (h2 : ¬ (836 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 836 :=
  by exact absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) (h1 : ¬ (837 - 2).Prime) (h2 : ¬ (837 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 837 :=
  by exact absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) (h1 : ¬ (838 - 2).Prime) (h2 : ¬ (838 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 838 :=
  by exact absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) (h1 : ¬ (839 - 2).Prime) (h2 : ¬ (839 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 839 :=
  ⟨827, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hp : Nat.Prime 840) (h1 : ¬ (840 - 2).Prime) (h2 : ¬ (840 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 840 :=
  by exact absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) (h1 : ¬ (841 - 2).Prime) (h2 : ¬ (841 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 841 :=
  by exact absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) (h1 : ¬ (842 - 2).Prime) (h2 : ¬ (842 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 842 :=
  by exact absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) (h1 : ¬ (843 - 2).Prime) (h2 : ¬ (843 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 843 :=
  by exact absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) (h1 : ¬ (844 - 2).Prime) (h2 : ¬ (844 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 844 :=
  by exact absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) (h1 : ¬ (845 - 2).Prime) (h2 : ¬ (845 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 845 :=
  by exact absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) (h1 : ¬ (846 - 2).Prime) (h2 : ¬ (846 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 846 :=
  by exact absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) (h1 : ¬ (847 - 2).Prime) (h2 : ¬ (847 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 847 :=
  by exact absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) (h1 : ¬ (848 - 2).Prime) (h2 : ¬ (848 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 848 :=
  by exact absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) (h1 : ¬ (849 - 2).Prime) (h2 : ¬ (849 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 849 :=
  by exact absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) (h1 : ¬ (850 - 2).Prime) (h2 : ¬ (850 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 850 :=
  by exact absurd hp (by norm_num)
private theorem exists_851 (hp : Nat.Prime 851) (h1 : ¬ (851 - 2).Prime) (h2 : ¬ (851 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 851 :=
  by exact absurd hp (by norm_num)
private theorem exists_852 (hp : Nat.Prime 852) (h1 : ¬ (852 - 2).Prime) (h2 : ¬ (852 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 852 :=
  by exact absurd hp (by norm_num)
private theorem exists_853 (hp : Nat.Prime 853) (h1 : ¬ (853 - 2).Prime) (h2 : ¬ (853 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 853 :=
  ⟨823, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hp : Nat.Prime 854) (h1 : ¬ (854 - 2).Prime) (h2 : ¬ (854 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 854 :=
  by exact absurd hp (by norm_num)
private theorem exists_855 (hp : Nat.Prime 855) (h1 : ¬ (855 - 2).Prime) (h2 : ¬ (855 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 855 :=
  by exact absurd hp (by norm_num)
private theorem exists_856 (hp : Nat.Prime 856) (h1 : ¬ (856 - 2).Prime) (h2 : ¬ (856 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 856 :=
  by exact absurd hp (by norm_num)
private theorem exists_857 (hp : Nat.Prime 857) (h1 : ¬ (857 - 2).Prime) (h2 : ¬ (857 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 857 :=
  ⟨827, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hp : Nat.Prime 858) (h1 : ¬ (858 - 2).Prime) (h2 : ¬ (858 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 858 :=
  by exact absurd hp (by norm_num)
private theorem exists_859 (hp : Nat.Prime 859) (h1 : ¬ (859 - 2).Prime) (h2 : ¬ (859 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 859 :=
  by exact absurd (by norm_num : Nat.Prime 857) h1
private theorem exists_860 (hp : Nat.Prime 860) (h1 : ¬ (860 - 2).Prime) (h2 : ¬ (860 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 860 :=
  by exact absurd hp (by norm_num)
private theorem exists_861 (hp : Nat.Prime 861) (h1 : ¬ (861 - 2).Prime) (h2 : ¬ (861 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 861 :=
  by exact absurd hp (by norm_num)
private theorem exists_862 (hp : Nat.Prime 862) (h1 : ¬ (862 - 2).Prime) (h2 : ¬ (862 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 862 :=
  by exact absurd hp (by norm_num)
private theorem exists_863 (hp : Nat.Prime 863) (h1 : ¬ (863 - 2).Prime) (h2 : ¬ (863 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 863 :=
  by exact absurd (by norm_num : Nat.Prime 857) h2
private theorem exists_864 (hp : Nat.Prime 864) (h1 : ¬ (864 - 2).Prime) (h2 : ¬ (864 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 864 :=
  by exact absurd hp (by norm_num)
private theorem exists_865 (hp : Nat.Prime 865) (h1 : ¬ (865 - 2).Prime) (h2 : ¬ (865 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 865 :=
  by exact absurd hp (by norm_num)
private theorem exists_866 (hp : Nat.Prime 866) (h1 : ¬ (866 - 2).Prime) (h2 : ¬ (866 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 866 :=
  by exact absurd hp (by norm_num)
private theorem exists_867 (hp : Nat.Prime 867) (h1 : ¬ (867 - 2).Prime) (h2 : ¬ (867 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 867 :=
  by exact absurd hp (by norm_num)
private theorem exists_868 (hp : Nat.Prime 868) (h1 : ¬ (868 - 2).Prime) (h2 : ¬ (868 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 868 :=
  by exact absurd hp (by norm_num)
private theorem exists_869 (hp : Nat.Prime 869) (h1 : ¬ (869 - 2).Prime) (h2 : ¬ (869 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 869 :=
  by exact absurd hp (by norm_num)
private theorem exists_870 (hp : Nat.Prime 870) (h1 : ¬ (870 - 2).Prime) (h2 : ¬ (870 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 870 :=
  by exact absurd hp (by norm_num)
private theorem exists_871 (hp : Nat.Prime 871) (h1 : ¬ (871 - 2).Prime) (h2 : ¬ (871 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 871 :=
  by exact absurd hp (by norm_num)
private theorem exists_872 (hp : Nat.Prime 872) (h1 : ¬ (872 - 2).Prime) (h2 : ¬ (872 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 872 :=
  by exact absurd hp (by norm_num)
private theorem exists_873 (hp : Nat.Prime 873) (h1 : ¬ (873 - 2).Prime) (h2 : ¬ (873 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 873 :=
  by exact absurd hp (by norm_num)
private theorem exists_874 (hp : Nat.Prime 874) (h1 : ¬ (874 - 2).Prime) (h2 : ¬ (874 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 874 :=
  by exact absurd hp (by norm_num)
private theorem exists_875 (hp : Nat.Prime 875) (h1 : ¬ (875 - 2).Prime) (h2 : ¬ (875 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 875 :=
  by exact absurd hp (by norm_num)
private theorem exists_876 (hp : Nat.Prime 876) (h1 : ¬ (876 - 2).Prime) (h2 : ¬ (876 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 876 :=
  by exact absurd hp (by norm_num)
private theorem exists_877 (hp : Nat.Prime 877) (h1 : ¬ (877 - 2).Prime) (h2 : ¬ (877 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 877 :=
  ⟨857, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hp : Nat.Prime 878) (h1 : ¬ (878 - 2).Prime) (h2 : ¬ (878 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 878 :=
  by exact absurd hp (by norm_num)
private theorem exists_879 (hp : Nat.Prime 879) (h1 : ¬ (879 - 2).Prime) (h2 : ¬ (879 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 879 :=
  by exact absurd hp (by norm_num)
private theorem exists_880 (hp : Nat.Prime 880) (h1 : ¬ (880 - 2).Prime) (h2 : ¬ (880 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 880 :=
  by exact absurd hp (by norm_num)
private theorem exists_881 (hp : Nat.Prime 881) (h1 : ¬ (881 - 2).Prime) (h2 : ¬ (881 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 881 :=
  ⟨839, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hp : Nat.Prime 882) (h1 : ¬ (882 - 2).Prime) (h2 : ¬ (882 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 882 :=
  by exact absurd hp (by norm_num)
private theorem exists_883 (hp : Nat.Prime 883) (h1 : ¬ (883 - 2).Prime) (h2 : ¬ (883 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 883 :=
  by exact absurd (by norm_num : Nat.Prime 881) h1
private theorem exists_884 (hp : Nat.Prime 884) (h1 : ¬ (884 - 2).Prime) (h2 : ¬ (884 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 884 :=
  by exact absurd hp (by norm_num)
private theorem exists_885 (hp : Nat.Prime 885) (h1 : ¬ (885 - 2).Prime) (h2 : ¬ (885 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 885 :=
  by exact absurd hp (by norm_num)
private theorem exists_886 (hp : Nat.Prime 886) (h1 : ¬ (886 - 2).Prime) (h2 : ¬ (886 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 886 :=
  by exact absurd hp (by norm_num)
private theorem exists_887 (hp : Nat.Prime 887) (h1 : ¬ (887 - 2).Prime) (h2 : ¬ (887 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 887 :=
  by exact absurd (by norm_num : Nat.Prime 881) h2
private theorem exists_888 (hp : Nat.Prime 888) (h1 : ¬ (888 - 2).Prime) (h2 : ¬ (888 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 888 :=
  by exact absurd hp (by norm_num)
private theorem exists_889 (hp : Nat.Prime 889) (h1 : ¬ (889 - 2).Prime) (h2 : ¬ (889 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 889 :=
  by exact absurd hp (by norm_num)
private theorem exists_890 (hp : Nat.Prime 890) (h1 : ¬ (890 - 2).Prime) (h2 : ¬ (890 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 890 :=
  by exact absurd hp (by norm_num)
private theorem exists_891 (hp : Nat.Prime 891) (h1 : ¬ (891 - 2).Prime) (h2 : ¬ (891 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 891 :=
  by exact absurd hp (by norm_num)
private theorem exists_892 (hp : Nat.Prime 892) (h1 : ¬ (892 - 2).Prime) (h2 : ¬ (892 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 892 :=
  by exact absurd hp (by norm_num)
private theorem exists_893 (hp : Nat.Prime 893) (h1 : ¬ (893 - 2).Prime) (h2 : ¬ (893 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 893 :=
  by exact absurd hp (by norm_num)
private theorem exists_894 (hp : Nat.Prime 894) (h1 : ¬ (894 - 2).Prime) (h2 : ¬ (894 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 894 :=
  by exact absurd hp (by norm_num)
private theorem exists_895 (hp : Nat.Prime 895) (h1 : ¬ (895 - 2).Prime) (h2 : ¬ (895 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 895 :=
  by exact absurd hp (by norm_num)
private theorem exists_896 (hp : Nat.Prime 896) (h1 : ¬ (896 - 2).Prime) (h2 : ¬ (896 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 896 :=
  by exact absurd hp (by norm_num)
private theorem exists_897 (hp : Nat.Prime 897) (h1 : ¬ (897 - 2).Prime) (h2 : ¬ (897 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 897 :=
  by exact absurd hp (by norm_num)
private theorem exists_898 (hp : Nat.Prime 898) (h1 : ¬ (898 - 2).Prime) (h2 : ¬ (898 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 898 :=
  by exact absurd hp (by norm_num)
private theorem exists_899 (hp : Nat.Prime 899) (h1 : ¬ (899 - 2).Prime) (h2 : ¬ (899 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 899 :=
  by exact absurd hp (by norm_num)
private theorem exists_900 (hp : Nat.Prime 900) (h1 : ¬ (900 - 2).Prime) (h2 : ¬ (900 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 900 :=
  by exact absurd hp (by norm_num)
private theorem exists_901 (hp : Nat.Prime 901) (h1 : ¬ (901 - 2).Prime) (h2 : ¬ (901 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 901 :=
  by exact absurd hp (by norm_num)
private theorem exists_902 (hp : Nat.Prime 902) (h1 : ¬ (902 - 2).Prime) (h2 : ¬ (902 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 902 :=
  by exact absurd hp (by norm_num)
private theorem exists_903 (hp : Nat.Prime 903) (h1 : ¬ (903 - 2).Prime) (h2 : ¬ (903 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 903 :=
  by exact absurd hp (by norm_num)
private theorem exists_904 (hp : Nat.Prime 904) (h1 : ¬ (904 - 2).Prime) (h2 : ¬ (904 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 904 :=
  by exact absurd hp (by norm_num)
private theorem exists_905 (hp : Nat.Prime 905) (h1 : ¬ (905 - 2).Prime) (h2 : ¬ (905 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 905 :=
  by exact absurd hp (by norm_num)
private theorem exists_906 (hp : Nat.Prime 906) (h1 : ¬ (906 - 2).Prime) (h2 : ¬ (906 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 906 :=
  by exact absurd hp (by norm_num)
private theorem exists_907 (hp : Nat.Prime 907) (h1 : ¬ (907 - 2).Prime) (h2 : ¬ (907 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 907 :=
  ⟨887, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hp : Nat.Prime 908) (h1 : ¬ (908 - 2).Prime) (h2 : ¬ (908 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 908 :=
  by exact absurd hp (by norm_num)
private theorem exists_909 (hp : Nat.Prime 909) (h1 : ¬ (909 - 2).Prime) (h2 : ¬ (909 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 909 :=
  by exact absurd hp (by norm_num)
private theorem exists_910 (hp : Nat.Prime 910) (h1 : ¬ (910 - 2).Prime) (h2 : ¬ (910 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 910 :=
  by exact absurd hp (by norm_num)
private theorem exists_911 (hp : Nat.Prime 911) (h1 : ¬ (911 - 2).Prime) (h2 : ¬ (911 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 911 :=
  ⟨881, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hp : Nat.Prime 912) (h1 : ¬ (912 - 2).Prime) (h2 : ¬ (912 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 912 :=
  by exact absurd hp (by norm_num)
private theorem exists_913 (hp : Nat.Prime 913) (h1 : ¬ (913 - 2).Prime) (h2 : ¬ (913 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 913 :=
  by exact absurd hp (by norm_num)
private theorem exists_914 (hp : Nat.Prime 914) (h1 : ¬ (914 - 2).Prime) (h2 : ¬ (914 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 914 :=
  by exact absurd hp (by norm_num)
private theorem exists_915 (hp : Nat.Prime 915) (h1 : ¬ (915 - 2).Prime) (h2 : ¬ (915 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 915 :=
  by exact absurd hp (by norm_num)
private theorem exists_916 (hp : Nat.Prime 916) (h1 : ¬ (916 - 2).Prime) (h2 : ¬ (916 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 916 :=
  by exact absurd hp (by norm_num)
private theorem exists_917 (hp : Nat.Prime 917) (h1 : ¬ (917 - 2).Prime) (h2 : ¬ (917 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 917 :=
  by exact absurd hp (by norm_num)
private theorem exists_918 (hp : Nat.Prime 918) (h1 : ¬ (918 - 2).Prime) (h2 : ¬ (918 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 918 :=
  by exact absurd hp (by norm_num)
private theorem exists_919 (hp : Nat.Prime 919) (h1 : ¬ (919 - 2).Prime) (h2 : ¬ (919 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 919 :=
  ⟨907, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hp : Nat.Prime 920) (h1 : ¬ (920 - 2).Prime) (h2 : ¬ (920 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 920 :=
  by exact absurd hp (by norm_num)
private theorem exists_921 (hp : Nat.Prime 921) (h1 : ¬ (921 - 2).Prime) (h2 : ¬ (921 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 921 :=
  by exact absurd hp (by norm_num)
private theorem exists_922 (hp : Nat.Prime 922) (h1 : ¬ (922 - 2).Prime) (h2 : ¬ (922 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 922 :=
  by exact absurd hp (by norm_num)
private theorem exists_923 (hp : Nat.Prime 923) (h1 : ¬ (923 - 2).Prime) (h2 : ¬ (923 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 923 :=
  by exact absurd hp (by norm_num)
private theorem exists_924 (hp : Nat.Prime 924) (h1 : ¬ (924 - 2).Prime) (h2 : ¬ (924 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 924 :=
  by exact absurd hp (by norm_num)
private theorem exists_925 (hp : Nat.Prime 925) (h1 : ¬ (925 - 2).Prime) (h2 : ¬ (925 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 925 :=
  by exact absurd hp (by norm_num)
private theorem exists_926 (hp : Nat.Prime 926) (h1 : ¬ (926 - 2).Prime) (h2 : ¬ (926 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 926 :=
  by exact absurd hp (by norm_num)
private theorem exists_927 (hp : Nat.Prime 927) (h1 : ¬ (927 - 2).Prime) (h2 : ¬ (927 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 927 :=
  by exact absurd hp (by norm_num)
private theorem exists_928 (hp : Nat.Prime 928) (h1 : ¬ (928 - 2).Prime) (h2 : ¬ (928 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 928 :=
  by exact absurd hp (by norm_num)
private theorem exists_929 (hp : Nat.Prime 929) (h1 : ¬ (929 - 2).Prime) (h2 : ¬ (929 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 929 :=
  ⟨887, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hp : Nat.Prime 930) (h1 : ¬ (930 - 2).Prime) (h2 : ¬ (930 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 930 :=
  by exact absurd hp (by norm_num)
private theorem exists_931 (hp : Nat.Prime 931) (h1 : ¬ (931 - 2).Prime) (h2 : ¬ (931 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 931 :=
  by exact absurd hp (by norm_num)
private theorem exists_932 (hp : Nat.Prime 932) (h1 : ¬ (932 - 2).Prime) (h2 : ¬ (932 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 932 :=
  by exact absurd hp (by norm_num)
private theorem exists_933 (hp : Nat.Prime 933) (h1 : ¬ (933 - 2).Prime) (h2 : ¬ (933 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 933 :=
  by exact absurd hp (by norm_num)
private theorem exists_934 (hp : Nat.Prime 934) (h1 : ¬ (934 - 2).Prime) (h2 : ¬ (934 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 934 :=
  by exact absurd hp (by norm_num)
private theorem exists_935 (hp : Nat.Prime 935) (h1 : ¬ (935 - 2).Prime) (h2 : ¬ (935 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 935 :=
  by exact absurd hp (by norm_num)
private theorem exists_936 (hp : Nat.Prime 936) (h1 : ¬ (936 - 2).Prime) (h2 : ¬ (936 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 936 :=
  by exact absurd hp (by norm_num)
private theorem exists_937 (hp : Nat.Prime 937) (h1 : ¬ (937 - 2).Prime) (h2 : ¬ (937 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 937 :=
  ⟨907, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hp : Nat.Prime 938) (h1 : ¬ (938 - 2).Prime) (h2 : ¬ (938 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 938 :=
  by exact absurd hp (by norm_num)
private theorem exists_939 (hp : Nat.Prime 939) (h1 : ¬ (939 - 2).Prime) (h2 : ¬ (939 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 939 :=
  by exact absurd hp (by norm_num)
private theorem exists_940 (hp : Nat.Prime 940) (h1 : ¬ (940 - 2).Prime) (h2 : ¬ (940 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 940 :=
  by exact absurd hp (by norm_num)
private theorem exists_941 (hp : Nat.Prime 941) (h1 : ¬ (941 - 2).Prime) (h2 : ¬ (941 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 941 :=
  ⟨929, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hp : Nat.Prime 942) (h1 : ¬ (942 - 2).Prime) (h2 : ¬ (942 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 942 :=
  by exact absurd hp (by norm_num)
private theorem exists_943 (hp : Nat.Prime 943) (h1 : ¬ (943 - 2).Prime) (h2 : ¬ (943 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 943 :=
  by exact absurd hp (by norm_num)
private theorem exists_944 (hp : Nat.Prime 944) (h1 : ¬ (944 - 2).Prime) (h2 : ¬ (944 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 944 :=
  by exact absurd hp (by norm_num)
private theorem exists_945 (hp : Nat.Prime 945) (h1 : ¬ (945 - 2).Prime) (h2 : ¬ (945 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 945 :=
  by exact absurd hp (by norm_num)
private theorem exists_946 (hp : Nat.Prime 946) (h1 : ¬ (946 - 2).Prime) (h2 : ¬ (946 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 946 :=
  by exact absurd hp (by norm_num)
private theorem exists_947 (hp : Nat.Prime 947) (h1 : ¬ (947 - 2).Prime) (h2 : ¬ (947 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 947 :=
  by exact absurd (by norm_num : Nat.Prime 941) h2
private theorem exists_948 (hp : Nat.Prime 948) (h1 : ¬ (948 - 2).Prime) (h2 : ¬ (948 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 948 :=
  by exact absurd hp (by norm_num)
private theorem exists_949 (hp : Nat.Prime 949) (h1 : ¬ (949 - 2).Prime) (h2 : ¬ (949 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 949 :=
  by exact absurd hp (by norm_num)
private theorem exists_950 (hp : Nat.Prime 950) (h1 : ¬ (950 - 2).Prime) (h2 : ¬ (950 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 950 :=
  by exact absurd hp (by norm_num)
private theorem exists_951 (hp : Nat.Prime 951) (h1 : ¬ (951 - 2).Prime) (h2 : ¬ (951 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 951 :=
  by exact absurd hp (by norm_num)
private theorem exists_952 (hp : Nat.Prime 952) (h1 : ¬ (952 - 2).Prime) (h2 : ¬ (952 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 952 :=
  by exact absurd hp (by norm_num)
private theorem exists_953 (hp : Nat.Prime 953) (h1 : ¬ (953 - 2).Prime) (h2 : ¬ (953 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 953 :=
  by exact absurd (by norm_num : Nat.Prime 947) h2
private theorem exists_954 (hp : Nat.Prime 954) (h1 : ¬ (954 - 2).Prime) (h2 : ¬ (954 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 954 :=
  by exact absurd hp (by norm_num)
private theorem exists_955 (hp : Nat.Prime 955) (h1 : ¬ (955 - 2).Prime) (h2 : ¬ (955 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 955 :=
  by exact absurd hp (by norm_num)
private theorem exists_956 (hp : Nat.Prime 956) (h1 : ¬ (956 - 2).Prime) (h2 : ¬ (956 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 956 :=
  by exact absurd hp (by norm_num)
private theorem exists_957 (hp : Nat.Prime 957) (h1 : ¬ (957 - 2).Prime) (h2 : ¬ (957 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 957 :=
  by exact absurd hp (by norm_num)
private theorem exists_958 (hp : Nat.Prime 958) (h1 : ¬ (958 - 2).Prime) (h2 : ¬ (958 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 958 :=
  by exact absurd hp (by norm_num)
private theorem exists_959 (hp : Nat.Prime 959) (h1 : ¬ (959 - 2).Prime) (h2 : ¬ (959 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 959 :=
  by exact absurd hp (by norm_num)
private theorem exists_960 (hp : Nat.Prime 960) (h1 : ¬ (960 - 2).Prime) (h2 : ¬ (960 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 960 :=
  by exact absurd hp (by norm_num)
private theorem exists_961 (hp : Nat.Prime 961) (h1 : ¬ (961 - 2).Prime) (h2 : ¬ (961 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 961 :=
  by exact absurd hp (by norm_num)
private theorem exists_962 (hp : Nat.Prime 962) (h1 : ¬ (962 - 2).Prime) (h2 : ¬ (962 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 962 :=
  by exact absurd hp (by norm_num)
private theorem exists_963 (hp : Nat.Prime 963) (h1 : ¬ (963 - 2).Prime) (h2 : ¬ (963 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 963 :=
  by exact absurd hp (by norm_num)
private theorem exists_964 (hp : Nat.Prime 964) (h1 : ¬ (964 - 2).Prime) (h2 : ¬ (964 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 964 :=
  by exact absurd hp (by norm_num)
private theorem exists_965 (hp : Nat.Prime 965) (h1 : ¬ (965 - 2).Prime) (h2 : ¬ (965 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 965 :=
  by exact absurd hp (by norm_num)
private theorem exists_966 (hp : Nat.Prime 966) (h1 : ¬ (966 - 2).Prime) (h2 : ¬ (966 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 966 :=
  by exact absurd hp (by norm_num)
private theorem exists_967 (hp : Nat.Prime 967) (h1 : ¬ (967 - 2).Prime) (h2 : ¬ (967 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 967 :=
  ⟨947, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hp : Nat.Prime 968) (h1 : ¬ (968 - 2).Prime) (h2 : ¬ (968 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 968 :=
  by exact absurd hp (by norm_num)
private theorem exists_969 (hp : Nat.Prime 969) (h1 : ¬ (969 - 2).Prime) (h2 : ¬ (969 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 969 :=
  by exact absurd hp (by norm_num)
private theorem exists_970 (hp : Nat.Prime 970) (h1 : ¬ (970 - 2).Prime) (h2 : ¬ (970 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 970 :=
  by exact absurd hp (by norm_num)
private theorem exists_971 (hp : Nat.Prime 971) (h1 : ¬ (971 - 2).Prime) (h2 : ¬ (971 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 971 :=
  ⟨941, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hp : Nat.Prime 972) (h1 : ¬ (972 - 2).Prime) (h2 : ¬ (972 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 972 :=
  by exact absurd hp (by norm_num)
private theorem exists_973 (hp : Nat.Prime 973) (h1 : ¬ (973 - 2).Prime) (h2 : ¬ (973 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 973 :=
  by exact absurd hp (by norm_num)
private theorem exists_974 (hp : Nat.Prime 974) (h1 : ¬ (974 - 2).Prime) (h2 : ¬ (974 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 974 :=
  by exact absurd hp (by norm_num)
private theorem exists_975 (hp : Nat.Prime 975) (h1 : ¬ (975 - 2).Prime) (h2 : ¬ (975 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 975 :=
  by exact absurd hp (by norm_num)
private theorem exists_976 (hp : Nat.Prime 976) (h1 : ¬ (976 - 2).Prime) (h2 : ¬ (976 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 976 :=
  by exact absurd hp (by norm_num)
private theorem exists_977 (hp : Nat.Prime 977) (h1 : ¬ (977 - 2).Prime) (h2 : ¬ (977 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 977 :=
  by exact absurd (by norm_num : Nat.Prime 971) h2
private theorem exists_978 (hp : Nat.Prime 978) (h1 : ¬ (978 - 2).Prime) (h2 : ¬ (978 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 978 :=
  by exact absurd hp (by norm_num)
private theorem exists_979 (hp : Nat.Prime 979) (h1 : ¬ (979 - 2).Prime) (h2 : ¬ (979 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 979 :=
  by exact absurd hp (by norm_num)
private theorem exists_980 (hp : Nat.Prime 980) (h1 : ¬ (980 - 2).Prime) (h2 : ¬ (980 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 980 :=
  by exact absurd hp (by norm_num)
private theorem exists_981 (hp : Nat.Prime 981) (h1 : ¬ (981 - 2).Prime) (h2 : ¬ (981 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 981 :=
  by exact absurd hp (by norm_num)
private theorem exists_982 (hp : Nat.Prime 982) (h1 : ¬ (982 - 2).Prime) (h2 : ¬ (982 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 982 :=
  by exact absurd hp (by norm_num)
private theorem exists_983 (hp : Nat.Prime 983) (h1 : ¬ (983 - 2).Prime) (h2 : ¬ (983 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 983 :=
  by exact absurd (by norm_num : Nat.Prime 977) h2
private theorem exists_984 (hp : Nat.Prime 984) (h1 : ¬ (984 - 2).Prime) (h2 : ¬ (984 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 984 :=
  by exact absurd hp (by norm_num)
private theorem exists_985 (hp : Nat.Prime 985) (h1 : ¬ (985 - 2).Prime) (h2 : ¬ (985 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 985 :=
  by exact absurd hp (by norm_num)
private theorem exists_986 (hp : Nat.Prime 986) (h1 : ¬ (986 - 2).Prime) (h2 : ¬ (986 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 986 :=
  by exact absurd hp (by norm_num)
private theorem exists_987 (hp : Nat.Prime 987) (h1 : ¬ (987 - 2).Prime) (h2 : ¬ (987 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 987 :=
  by exact absurd hp (by norm_num)
private theorem exists_988 (hp : Nat.Prime 988) (h1 : ¬ (988 - 2).Prime) (h2 : ¬ (988 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 988 :=
  by exact absurd hp (by norm_num)
private theorem exists_989 (hp : Nat.Prime 989) (h1 : ¬ (989 - 2).Prime) (h2 : ¬ (989 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 989 :=
  by exact absurd hp (by norm_num)
private theorem exists_990 (hp : Nat.Prime 990) (h1 : ¬ (990 - 2).Prime) (h2 : ¬ (990 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 990 :=
  by exact absurd hp (by norm_num)
private theorem exists_991 (hp : Nat.Prime 991) (h1 : ¬ (991 - 2).Prime) (h2 : ¬ (991 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 991 :=
  ⟨971, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hp : Nat.Prime 992) (h1 : ¬ (992 - 2).Prime) (h2 : ¬ (992 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 992 :=
  by exact absurd hp (by norm_num)
private theorem exists_993 (hp : Nat.Prime 993) (h1 : ¬ (993 - 2).Prime) (h2 : ¬ (993 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 993 :=
  by exact absurd hp (by norm_num)
private theorem exists_994 (hp : Nat.Prime 994) (h1 : ¬ (994 - 2).Prime) (h2 : ¬ (994 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 994 :=
  by exact absurd hp (by norm_num)
private theorem exists_995 (hp : Nat.Prime 995) (h1 : ¬ (995 - 2).Prime) (h2 : ¬ (995 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 995 :=
  by exact absurd hp (by norm_num)
private theorem exists_996 (hp : Nat.Prime 996) (h1 : ¬ (996 - 2).Prime) (h2 : ¬ (996 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 996 :=
  by exact absurd hp (by norm_num)
private theorem exists_997 (hp : Nat.Prime 997) (h1 : ¬ (997 - 2).Prime) (h2 : ¬ (997 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 997 :=
  by exact absurd (by norm_num : Nat.Prime 991) h2
private theorem exists_998 (hp : Nat.Prime 998) (h1 : ¬ (998 - 2).Prime) (h2 : ¬ (998 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 998 :=
  by exact absurd hp (by norm_num)
private theorem exists_999 (hp : Nat.Prime 999) (h1 : ¬ (999 - 2).Prime) (h2 : ¬ (999 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 999 :=
  by exact absurd hp (by norm_num)
private theorem exists_1000 (hp : Nat.Prime 1000) (h1 : ¬ (1000 - 2).Prime) (h2 : ¬ (1000 - 6).Prime) : ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = 1000 :=
  by exact absurd hp (by norm_num)

private theorem block_801_825 (p : ℕ) (hlo : 801 ≤ p) (hhi : p ≤ 825) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_801 h0 h1 h2
  · exact exists_802 h0 h1 h2
  · exact exists_803 h0 h1 h2
  · exact exists_804 h0 h1 h2
  · exact exists_805 h0 h1 h2
  · exact exists_806 h0 h1 h2
  · exact exists_807 h0 h1 h2
  · exact exists_808 h0 h1 h2
  · exact exists_809 h0 h1 h2
  · exact exists_810 h0 h1 h2
  · exact exists_811 h0 h1 h2
  · exact exists_812 h0 h1 h2
  · exact exists_813 h0 h1 h2
  · exact exists_814 h0 h1 h2
  · exact exists_815 h0 h1 h2
  · exact exists_816 h0 h1 h2
  · exact exists_817 h0 h1 h2
  · exact exists_818 h0 h1 h2
  · exact exists_819 h0 h1 h2
  · exact exists_820 h0 h1 h2
  · exact exists_821 h0 h1 h2
  · exact exists_822 h0 h1 h2
  · exact exists_823 h0 h1 h2
  · exact exists_824 h0 h1 h2
  · exact exists_825 h0 h1 h2
private theorem block_826_850 (p : ℕ) (hlo : 826 ≤ p) (hhi : p ≤ 850) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_826 h0 h1 h2
  · exact exists_827 h0 h1 h2
  · exact exists_828 h0 h1 h2
  · exact exists_829 h0 h1 h2
  · exact exists_830 h0 h1 h2
  · exact exists_831 h0 h1 h2
  · exact exists_832 h0 h1 h2
  · exact exists_833 h0 h1 h2
  · exact exists_834 h0 h1 h2
  · exact exists_835 h0 h1 h2
  · exact exists_836 h0 h1 h2
  · exact exists_837 h0 h1 h2
  · exact exists_838 h0 h1 h2
  · exact exists_839 h0 h1 h2
  · exact exists_840 h0 h1 h2
  · exact exists_841 h0 h1 h2
  · exact exists_842 h0 h1 h2
  · exact exists_843 h0 h1 h2
  · exact exists_844 h0 h1 h2
  · exact exists_845 h0 h1 h2
  · exact exists_846 h0 h1 h2
  · exact exists_847 h0 h1 h2
  · exact exists_848 h0 h1 h2
  · exact exists_849 h0 h1 h2
  · exact exists_850 h0 h1 h2
private theorem block_851_875 (p : ℕ) (hlo : 851 ≤ p) (hhi : p ≤ 875) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_851 h0 h1 h2
  · exact exists_852 h0 h1 h2
  · exact exists_853 h0 h1 h2
  · exact exists_854 h0 h1 h2
  · exact exists_855 h0 h1 h2
  · exact exists_856 h0 h1 h2
  · exact exists_857 h0 h1 h2
  · exact exists_858 h0 h1 h2
  · exact exists_859 h0 h1 h2
  · exact exists_860 h0 h1 h2
  · exact exists_861 h0 h1 h2
  · exact exists_862 h0 h1 h2
  · exact exists_863 h0 h1 h2
  · exact exists_864 h0 h1 h2
  · exact exists_865 h0 h1 h2
  · exact exists_866 h0 h1 h2
  · exact exists_867 h0 h1 h2
  · exact exists_868 h0 h1 h2
  · exact exists_869 h0 h1 h2
  · exact exists_870 h0 h1 h2
  · exact exists_871 h0 h1 h2
  · exact exists_872 h0 h1 h2
  · exact exists_873 h0 h1 h2
  · exact exists_874 h0 h1 h2
  · exact exists_875 h0 h1 h2
private theorem block_876_900 (p : ℕ) (hlo : 876 ≤ p) (hhi : p ≤ 900) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_876 h0 h1 h2
  · exact exists_877 h0 h1 h2
  · exact exists_878 h0 h1 h2
  · exact exists_879 h0 h1 h2
  · exact exists_880 h0 h1 h2
  · exact exists_881 h0 h1 h2
  · exact exists_882 h0 h1 h2
  · exact exists_883 h0 h1 h2
  · exact exists_884 h0 h1 h2
  · exact exists_885 h0 h1 h2
  · exact exists_886 h0 h1 h2
  · exact exists_887 h0 h1 h2
  · exact exists_888 h0 h1 h2
  · exact exists_889 h0 h1 h2
  · exact exists_890 h0 h1 h2
  · exact exists_891 h0 h1 h2
  · exact exists_892 h0 h1 h2
  · exact exists_893 h0 h1 h2
  · exact exists_894 h0 h1 h2
  · exact exists_895 h0 h1 h2
  · exact exists_896 h0 h1 h2
  · exact exists_897 h0 h1 h2
  · exact exists_898 h0 h1 h2
  · exact exists_899 h0 h1 h2
  · exact exists_900 h0 h1 h2
private theorem block_901_925 (p : ℕ) (hlo : 901 ≤ p) (hhi : p ≤ 925) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_901 h0 h1 h2
  · exact exists_902 h0 h1 h2
  · exact exists_903 h0 h1 h2
  · exact exists_904 h0 h1 h2
  · exact exists_905 h0 h1 h2
  · exact exists_906 h0 h1 h2
  · exact exists_907 h0 h1 h2
  · exact exists_908 h0 h1 h2
  · exact exists_909 h0 h1 h2
  · exact exists_910 h0 h1 h2
  · exact exists_911 h0 h1 h2
  · exact exists_912 h0 h1 h2
  · exact exists_913 h0 h1 h2
  · exact exists_914 h0 h1 h2
  · exact exists_915 h0 h1 h2
  · exact exists_916 h0 h1 h2
  · exact exists_917 h0 h1 h2
  · exact exists_918 h0 h1 h2
  · exact exists_919 h0 h1 h2
  · exact exists_920 h0 h1 h2
  · exact exists_921 h0 h1 h2
  · exact exists_922 h0 h1 h2
  · exact exists_923 h0 h1 h2
  · exact exists_924 h0 h1 h2
  · exact exists_925 h0 h1 h2
private theorem block_926_950 (p : ℕ) (hlo : 926 ≤ p) (hhi : p ≤ 950) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_926 h0 h1 h2
  · exact exists_927 h0 h1 h2
  · exact exists_928 h0 h1 h2
  · exact exists_929 h0 h1 h2
  · exact exists_930 h0 h1 h2
  · exact exists_931 h0 h1 h2
  · exact exists_932 h0 h1 h2
  · exact exists_933 h0 h1 h2
  · exact exists_934 h0 h1 h2
  · exact exists_935 h0 h1 h2
  · exact exists_936 h0 h1 h2
  · exact exists_937 h0 h1 h2
  · exact exists_938 h0 h1 h2
  · exact exists_939 h0 h1 h2
  · exact exists_940 h0 h1 h2
  · exact exists_941 h0 h1 h2
  · exact exists_942 h0 h1 h2
  · exact exists_943 h0 h1 h2
  · exact exists_944 h0 h1 h2
  · exact exists_945 h0 h1 h2
  · exact exists_946 h0 h1 h2
  · exact exists_947 h0 h1 h2
  · exact exists_948 h0 h1 h2
  · exact exists_949 h0 h1 h2
  · exact exists_950 h0 h1 h2
private theorem block_951_975 (p : ℕ) (hlo : 951 ≤ p) (hhi : p ≤ 975) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_951 h0 h1 h2
  · exact exists_952 h0 h1 h2
  · exact exists_953 h0 h1 h2
  · exact exists_954 h0 h1 h2
  · exact exists_955 h0 h1 h2
  · exact exists_956 h0 h1 h2
  · exact exists_957 h0 h1 h2
  · exact exists_958 h0 h1 h2
  · exact exists_959 h0 h1 h2
  · exact exists_960 h0 h1 h2
  · exact exists_961 h0 h1 h2
  · exact exists_962 h0 h1 h2
  · exact exists_963 h0 h1 h2
  · exact exists_964 h0 h1 h2
  · exact exists_965 h0 h1 h2
  · exact exists_966 h0 h1 h2
  · exact exists_967 h0 h1 h2
  · exact exists_968 h0 h1 h2
  · exact exists_969 h0 h1 h2
  · exact exists_970 h0 h1 h2
  · exact exists_971 h0 h1 h2
  · exact exists_972 h0 h1 h2
  · exact exists_973 h0 h1 h2
  · exact exists_974 h0 h1 h2
  · exact exists_975 h0 h1 h2
private theorem block_976_1000 (p : ℕ) (hlo : 976 ≤ p) (hhi : p ≤ 1000) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  interval_cases p
  · exact exists_976 h0 h1 h2
  · exact exists_977 h0 h1 h2
  · exact exists_978 h0 h1 h2
  · exact exists_979 h0 h1 h2
  · exact exists_980 h0 h1 h2
  · exact exists_981 h0 h1 h2
  · exact exists_982 h0 h1 h2
  · exact exists_983 h0 h1 h2
  · exact exists_984 h0 h1 h2
  · exact exists_985 h0 h1 h2
  · exact exists_986 h0 h1 h2
  · exact exists_987 h0 h1 h2
  · exact exists_988 h0 h1 h2
  · exact exists_989 h0 h1 h2
  · exact exists_990 h0 h1 h2
  · exact exists_991 h0 h1 h2
  · exact exists_992 h0 h1 h2
  · exact exists_993 h0 h1 h2
  · exact exists_994 h0 h1 h2
  · exact exists_995 h0 h1 h2
  · exact exists_996 h0 h1 h2
  · exact exists_997 h0 h1 h2
  · exact exists_998 h0 h1 h2
  · exact exists_999 h0 h1 h2
  · exact exists_1000 h0 h1 h2

private theorem of_range (p : ℕ) (hlo : 801 ≤ p) (hN : p ≤ 1000) (h0 : p.Prime) (h1 : ¬ (p - 2).Prime) (h2 : ¬ (p - 6).Prime) :
    ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p := by
  rcases Nat.lt_or_ge p 826 with h826 | h826
  · exact block_801_825 p hlo (Nat.lt_succ_iff.mp h826) h0 h1 h2
  rcases Nat.lt_or_ge p 851 with h851 | h851
  · exact block_826_850 p h826 (Nat.lt_succ_iff.mp h851) h0 h1 h2
  rcases Nat.lt_or_ge p 876 with h876 | h876
  · exact block_851_875 p h851 (Nat.lt_succ_iff.mp h876) h0 h1 h2
  rcases Nat.lt_or_ge p 901 with h901 | h901
  · exact block_876_900 p h876 (Nat.lt_succ_iff.mp h901) h0 h1 h2
  rcases Nat.lt_or_ge p 926 with h926 | h926
  · exact block_901_925 p h901 (Nat.lt_succ_iff.mp h926) h0 h1 h2
  rcases Nat.lt_or_ge p 951 with h951 | h951
  · exact block_926_950 p h926 (Nat.lt_succ_iff.mp h951) h0 h1 h2
  rcases Nat.lt_or_ge p 976 with h976 | h976
  · exact block_951_975 p h951 (Nat.lt_succ_iff.mp h976) h0 h1 h2
  exact block_976_1000 p h976 hN h0 h1 h2

def H1 : Prop := ∀ p : ℕ, 800 < p → p ≤ 1000 → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

def H2 : Prop := ∀ p : ℕ, 1000 < p → p.Prime → ¬ (p - 2).Prime → ¬ (p - 6).Prime → ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ q + j * (j + 1) = p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2
  have hl : 801 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a144590_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2
  by_cases hle : p ≤ 1000
  · exact h1 p hlo hle a0 a1 a2
  · exact h2 p (by omega) a0 a1 a2

end OMA.R_oeis_a144590_R1_H2_R1_H2_R1_H2_R1
