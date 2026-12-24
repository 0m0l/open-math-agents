import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3970 (cases in [3821, 3970]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem case_3821 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3821 ∧ (3821 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3822 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3822 ∧ (3822 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3823 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3823 ∧ (3823 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3824 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3824 ∧ (3824 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3825 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3825 ∧ (3825 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3826 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3826 ∧ (3826 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3827 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3827 ∧ (3827 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3828 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3828 ∧ (3828 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3829 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3829 ∧ (3829 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3830 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3830 ∧ (3830 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3831 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3831 ∧ (3831 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3832 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3832 ∧ (3832 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3833 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3833 ∧ (3833 * k + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem case_3834 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3834 ∧ (3834 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3835 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3835 ∧ (3835 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3836 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3836 ∧ (3836 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3837 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3837 ∧ (3837 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3838 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3838 ∧ (3838 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3839 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3839 ∧ (3839 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3840 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3840 ∧ (3840 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3841 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3841 ∧ (3841 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3842 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3842 ∧ (3842 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3843 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3843 ∧ (3843 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3844 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3844 ∧ (3844 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3845 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3845 ∧ (3845 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3846 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3846 ∧ (3846 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3847 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3847 ∧ (3847 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3848 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3848 ∧ (3848 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem case_3849 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3849 ∧ (3849 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3850 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3850 ∧ (3850 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3851 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3851 ∧ (3851 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3852 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3852 ∧ (3852 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3853 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3853 ∧ (3853 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3854 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3854 ∧ (3854 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem case_3855 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3855 ∧ (3855 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3856 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3856 ∧ (3856 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3857 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3857 ∧ (3857 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3858 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3858 ∧ (3858 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3859 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3859 ∧ (3859 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3860 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3860 ∧ (3860 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3861 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3861 ∧ (3861 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3862 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3862 ∧ (3862 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3863 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3863 ∧ (3863 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3864 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3864 ∧ (3864 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3865 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3865 ∧ (3865 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3866 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3866 ∧ (3866 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3867 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3867 ∧ (3867 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3868 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3868 ∧ (3868 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3869 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3869 ∧ (3869 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3870 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3870 ∧ (3870 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3871 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3871 ∧ (3871 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3872 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3872 ∧ (3872 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3873 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3873 ∧ (3873 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3874 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3874 ∧ (3874 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3875 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3875 ∧ (3875 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3876 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3876 ∧ (3876 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3877 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3877 ∧ (3877 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem case_3878 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3878 ∧ (3878 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3879 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3879 ∧ (3879 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3880 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3880 ∧ (3880 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3881 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3881 ∧ (3881 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3882 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3882 ∧ (3882 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3883 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3883 ∧ (3883 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3884 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3884 ∧ (3884 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3885 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3885 ∧ (3885 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3886 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3886 ∧ (3886 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3887 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3887 ∧ (3887 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3888 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3888 ∧ (3888 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3889 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3889 ∧ (3889 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3890 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3890 ∧ (3890 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3891 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3891 ∧ (3891 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem case_3892 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3892 ∧ (3892 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3893 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3893 ∧ (3893 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3894 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3894 ∧ (3894 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3895 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3895 ∧ (3895 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3896 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3896 ∧ (3896 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3897 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3897 ∧ (3897 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3898 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3898 ∧ (3898 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem case_3899 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3899 ∧ (3899 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3900 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3900 ∧ (3900 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3901 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3901 ∧ (3901 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3902 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3902 ∧ (3902 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem case_3903 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3903 ∧ (3903 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem case_3904 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3904 ∧ (3904 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3905 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3905 ∧ (3905 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3906 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3906 ∧ (3906 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3907 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3907 ∧ (3907 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3908 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3908 ∧ (3908 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3909 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3909 ∧ (3909 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3910 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3910 ∧ (3910 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3911 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3911 ∧ (3911 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3912 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3912 ∧ (3912 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3913 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3913 ∧ (3913 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3914 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3914 ∧ (3914 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3915 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3915 ∧ (3915 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3916 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3916 ∧ (3916 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3917 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3917 ∧ (3917 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3918 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3918 ∧ (3918 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3919 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3919 ∧ (3919 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3920 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3920 ∧ (3920 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3921 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3921 ∧ (3921 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem case_3922 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3922 ∧ (3922 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3923 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3923 ∧ (3923 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3924 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3924 ∧ (3924 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3925 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3925 ∧ (3925 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3926 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3926 ∧ (3926 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3927 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3927 ∧ (3927 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3928 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3928 ∧ (3928 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3929 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3929 ∧ (3929 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3930 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3930 ∧ (3930 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3931 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3931 ∧ (3931 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3932 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3932 ∧ (3932 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3933 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3933 ∧ (3933 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3934 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3934 ∧ (3934 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3935 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3935 ∧ (3935 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3936 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3936 ∧ (3936 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3937 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3937 ∧ (3937 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3938 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3938 ∧ (3938 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3939 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3939 ∧ (3939 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3940 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3940 ∧ (3940 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3941 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3941 ∧ (3941 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3942 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3942 ∧ (3942 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3943 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3943 ∧ (3943 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3944 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3944 ∧ (3944 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3945 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3945 ∧ (3945 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3946 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3946 ∧ (3946 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3947 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3947 ∧ (3947 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3948 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3948 ∧ (3948 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3949 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3949 ∧ (3949 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3950 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3950 ∧ (3950 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3951 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3951 ∧ (3951 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3952 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3952 ∧ (3952 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3953 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3953 ∧ (3953 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3954 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3954 ∧ (3954 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3955 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3955 ∧ (3955 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3956 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3956 ∧ (3956 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3957 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3957 ∧ (3957 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3958 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3958 ∧ (3958 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3959 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3959 ∧ (3959 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3960 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3960 ∧ (3960 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3961 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3961 ∧ (3961 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3962 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3962 ∧ (3962 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3963 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3963 ∧ (3963 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3964 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3964 ∧ (3964 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3965 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3965 ∧ (3965 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3966 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3966 ∧ (3966 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3967 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3967 ∧ (3967 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3968 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3968 ∧ (3968 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3969 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3969 ∧ (3969 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3970 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3970 ∧ (3970 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem block_3821_3845 (n : ℕ) (hlo : 3821 ≤ n) (hhi : n ≤ 3845) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3821
  · exact case_3822
  · exact case_3823
  · exact case_3824
  · exact case_3825
  · exact case_3826
  · exact case_3827
  · exact case_3828
  · exact case_3829
  · exact case_3830
  · exact case_3831
  · exact case_3832
  · exact case_3833
  · exact case_3834
  · exact case_3835
  · exact case_3836
  · exact case_3837
  · exact case_3838
  · exact case_3839
  · exact case_3840
  · exact case_3841
  · exact case_3842
  · exact case_3843
  · exact case_3844
  · exact case_3845
private theorem block_3846_3870 (n : ℕ) (hlo : 3846 ≤ n) (hhi : n ≤ 3870) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3846
  · exact case_3847
  · exact case_3848
  · exact case_3849
  · exact case_3850
  · exact case_3851
  · exact case_3852
  · exact case_3853
  · exact case_3854
  · exact case_3855
  · exact case_3856
  · exact case_3857
  · exact case_3858
  · exact case_3859
  · exact case_3860
  · exact case_3861
  · exact case_3862
  · exact case_3863
  · exact case_3864
  · exact case_3865
  · exact case_3866
  · exact case_3867
  · exact case_3868
  · exact case_3869
  · exact case_3870
private theorem block_3871_3895 (n : ℕ) (hlo : 3871 ≤ n) (hhi : n ≤ 3895) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3871
  · exact case_3872
  · exact case_3873
  · exact case_3874
  · exact case_3875
  · exact case_3876
  · exact case_3877
  · exact case_3878
  · exact case_3879
  · exact case_3880
  · exact case_3881
  · exact case_3882
  · exact case_3883
  · exact case_3884
  · exact case_3885
  · exact case_3886
  · exact case_3887
  · exact case_3888
  · exact case_3889
  · exact case_3890
  · exact case_3891
  · exact case_3892
  · exact case_3893
  · exact case_3894
  · exact case_3895
private theorem block_3896_3920 (n : ℕ) (hlo : 3896 ≤ n) (hhi : n ≤ 3920) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3896
  · exact case_3897
  · exact case_3898
  · exact case_3899
  · exact case_3900
  · exact case_3901
  · exact case_3902
  · exact case_3903
  · exact case_3904
  · exact case_3905
  · exact case_3906
  · exact case_3907
  · exact case_3908
  · exact case_3909
  · exact case_3910
  · exact case_3911
  · exact case_3912
  · exact case_3913
  · exact case_3914
  · exact case_3915
  · exact case_3916
  · exact case_3917
  · exact case_3918
  · exact case_3919
  · exact case_3920
private theorem block_3921_3945 (n : ℕ) (hlo : 3921 ≤ n) (hhi : n ≤ 3945) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3921
  · exact case_3922
  · exact case_3923
  · exact case_3924
  · exact case_3925
  · exact case_3926
  · exact case_3927
  · exact case_3928
  · exact case_3929
  · exact case_3930
  · exact case_3931
  · exact case_3932
  · exact case_3933
  · exact case_3934
  · exact case_3935
  · exact case_3936
  · exact case_3937
  · exact case_3938
  · exact case_3939
  · exact case_3940
  · exact case_3941
  · exact case_3942
  · exact case_3943
  · exact case_3944
  · exact case_3945
private theorem block_3946_3970 (n : ℕ) (hlo : 3946 ≤ n) (hhi : n ≤ 3970) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3946
  · exact case_3947
  · exact case_3948
  · exact case_3949
  · exact case_3950
  · exact case_3951
  · exact case_3952
  · exact case_3953
  · exact case_3954
  · exact case_3955
  · exact case_3956
  · exact case_3957
  · exact case_3958
  · exact case_3959
  · exact case_3960
  · exact case_3961
  · exact case_3962
  · exact case_3963
  · exact case_3964
  · exact case_3965
  · exact case_3966
  · exact case_3967
  · exact case_3968
  · exact case_3969
  · exact case_3970

def H1 : Prop := ∀ n : ℕ, 3820 < n → n ≤ 3970 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 3970 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have h1 : 3821 ≤ n := by omega
  rcases Nat.lt_or_ge n 3846 with h3846 | h3846
  · exact block_3821_3845 n h1 (Nat.lt_succ_iff.mp h3846)
  rcases Nat.lt_or_ge n 3871 with h3871 | h3871
  · exact block_3846_3870 n h3846 (Nat.lt_succ_iff.mp h3871)
  rcases Nat.lt_or_ge n 3896 with h3896 | h3896
  · exact block_3871_3895 n h3871 (Nat.lt_succ_iff.mp h3896)
  rcases Nat.lt_or_ge n 3921 with h3921 | h3921
  · exact block_3896_3920 n h3896 (Nat.lt_succ_iff.mp h3921)
  rcases Nat.lt_or_ge n 3946 with h3946 | h3946
  · exact block_3921_3945 n h3921 (Nat.lt_succ_iff.mp h3946)
  exact block_3946_3970 n h3946 hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3970
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
