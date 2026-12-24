import OMAReductions.R_oeis_a241535_R1_H2_R1_H2_R1
import Mathlib

/-
  Every even n with 771 ≤ n ≤ 1070 is a sum of two semiprimes.
  The leftover is every even semiprime n > 1070.
-/

namespace OMA.R_oeis_a241535_R1_H2_R1_H2_R1_H2_R1

private theorem exists_771 (he : Even 771) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 771 = a + b :=
  absurd he (by decide)
private theorem exists_772 (_ : Even 772) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 772 = a + b :=
  ⟨6, 766, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 383, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_773 (he : Even 773) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 773 = a + b :=
  absurd he (by decide)
private theorem exists_774 (_ : Even 774) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 774 = a + b :=
  ⟨21, 753, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 251, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_775 (he : Even 775) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 775 = a + b :=
  absurd he (by decide)
private theorem exists_776 (_ : Even 776) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 776 = a + b :=
  ⟨9, 767, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_777 (he : Even 777) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 777 = a + b :=
  absurd he (by decide)
private theorem exists_778 (_ : Even 778) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 778 = a + b :=
  ⟨15, 763, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_779 (he : Even 779) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 779 = a + b :=
  absurd he (by decide)
private theorem exists_780 (_ : Even 780) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 780 = a + b :=
  ⟨9, 771, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 257, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_781 (he : Even 781) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 781 = a + b :=
  absurd he (by decide)
private theorem exists_782 (_ : Even 782) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 782 = a + b :=
  ⟨4, 778, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 389, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_783 (he : Even 783) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 783 = a + b :=
  absurd he (by decide)
private theorem exists_784 (_ : Even 784) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 784 = a + b :=
  ⟨6, 778, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 389, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_785 (he : Even 785) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 785 = a + b :=
  absurd he (by decide)
private theorem exists_786 (_ : Even 786) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 786 = a + b :=
  ⟨15, 771, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 257, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_787 (he : Even 787) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 787 = a + b :=
  absurd he (by decide)
private theorem exists_788 (_ : Even 788) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 788 = a + b :=
  ⟨9, 779, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_789 (he : Even 789) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 789 = a + b :=
  absurd he (by decide)
private theorem exists_790 (_ : Even 790) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 790 = a + b :=
  ⟨9, 781, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_791 (he : Even 791) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 791 = a + b :=
  absurd he (by decide)
private theorem exists_792 (_ : Even 792) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 792 = a + b :=
  ⟨14, 778, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 389, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_793 (he : Even 793) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 793 = a + b :=
  absurd he (by decide)
private theorem exists_794 (_ : Even 794) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 794 = a + b :=
  ⟨9, 785, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_795 (he : Even 795) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 795 = a + b :=
  absurd he (by decide)
private theorem exists_796 (_ : Even 796) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 796 = a + b :=
  ⟨15, 781, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_797 (he : Even 797) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 797 = a + b :=
  absurd he (by decide)
private theorem exists_798 (_ : Even 798) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 798 = a + b :=
  ⟨4, 794, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 397, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_799 (he : Even 799) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 799 = a + b :=
  absurd he (by decide)
private theorem exists_800 (_ : Even 800) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 800 = a + b :=
  ⟨6, 794, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 397, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_801 (he : Even 801) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 801 = a + b :=
  absurd he (by decide)
private theorem exists_802 (_ : Even 802) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 802 = a + b :=
  ⟨9, 793, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_803 (he : Even 803) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 803 = a + b :=
  absurd he (by decide)
private theorem exists_804 (_ : Even 804) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 804 = a + b :=
  ⟨10, 794, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 397, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_805 (he : Even 805) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 805 = a + b :=
  absurd he (by decide)
private theorem exists_806 (_ : Even 806) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 806 = a + b :=
  ⟨4, 802, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 401, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_807 (he : Even 807) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 807 = a + b :=
  absurd he (by decide)
private theorem exists_808 (_ : Even 808) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 808 = a + b :=
  ⟨6, 802, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 401, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_809 (he : Even 809) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 809 = a + b :=
  absurd he (by decide)
private theorem exists_810 (_ : Even 810) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 810 = a + b :=
  ⟨21, 789, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 263, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_811 (he : Even 811) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 811 = a + b :=
  absurd he (by decide)
private theorem exists_812 (_ : Even 812) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 812 = a + b :=
  ⟨9, 803, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_813 (he : Even 813) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 813 = a + b :=
  absurd he (by decide)
private theorem exists_814 (_ : Even 814) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 814 = a + b :=
  ⟨15, 799, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨17, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_815 (he : Even 815) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 815 = a + b :=
  absurd he (by decide)
private theorem exists_816 (_ : Even 816) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 816 = a + b :=
  ⟨9, 807, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 269, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_817 (he : Even 817) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 817 = a + b :=
  absurd he (by decide)
private theorem exists_818 (_ : Even 818) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 818 = a + b :=
  ⟨15, 803, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_819 (he : Even 819) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 819 = a + b :=
  absurd he (by decide)
private theorem exists_820 (_ : Even 820) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 820 = a + b :=
  ⟨21, 799, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨17, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_821 (he : Even 821) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 821 = a + b :=
  absurd he (by decide)
private theorem exists_822 (_ : Even 822) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 822 = a + b :=
  ⟨4, 818, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 409, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_823 (he : Even 823) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 823 = a + b :=
  absurd he (by decide)
private theorem exists_824 (_ : Even 824) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 824 = a + b :=
  ⟨6, 818, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 409, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_825 (he : Even 825) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 825 = a + b :=
  absurd he (by decide)
private theorem exists_826 (_ : Even 826) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 826 = a + b :=
  ⟨9, 817, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_827 (he : Even 827) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 827 = a + b :=
  absurd he (by decide)
private theorem exists_828 (_ : Even 828) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 828 = a + b :=
  ⟨10, 818, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 409, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_829 (he : Even 829) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 829 = a + b :=
  absurd he (by decide)
private theorem exists_830 (_ : Even 830) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 830 = a + b :=
  ⟨15, 815, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_831 (he : Even 831) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 831 = a + b :=
  absurd he (by decide)
private theorem exists_832 (_ : Even 832) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 832 = a + b :=
  ⟨14, 818, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 409, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_833 (he : Even 833) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 833 = a + b :=
  absurd he (by decide)
private theorem exists_834 (_ : Even 834) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 834 = a + b :=
  ⟨21, 813, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 271, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_835 (he : Even 835) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 835 = a + b :=
  absurd he (by decide)
private theorem exists_836 (_ : Even 836) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 836 = a + b :=
  ⟨21, 815, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_837 (he : Even 837) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 837 = a + b :=
  absurd he (by decide)
private theorem exists_838 (_ : Even 838) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 838 = a + b :=
  ⟨21, 817, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨19, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_839 (he : Even 839) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 839 = a + b :=
  absurd he (by decide)
private theorem exists_840 (_ : Even 840) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 840 = a + b :=
  ⟨9, 831, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 277, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_841 (he : Even 841) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 841 = a + b :=
  absurd he (by decide)
private theorem exists_842 (_ : Even 842) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 842 = a + b :=
  ⟨4, 838, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 419, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_843 (he : Even 843) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 843 = a + b :=
  absurd he (by decide)
private theorem exists_844 (_ : Even 844) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 844 = a + b :=
  ⟨6, 838, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 419, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_845 (he : Even 845) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 845 = a + b :=
  absurd he (by decide)
private theorem exists_846 (_ : Even 846) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 846 = a + b :=
  ⟨4, 842, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 421, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_847 (he : Even 847) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 847 = a + b :=
  absurd he (by decide)
private theorem exists_848 (_ : Even 848) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 848 = a + b :=
  ⟨6, 842, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 421, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_849 (he : Even 849) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 849 = a + b :=
  absurd he (by decide)
private theorem exists_850 (_ : Even 850) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 850 = a + b :=
  ⟨9, 841, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨29, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_851 (he : Even 851) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 851 = a + b :=
  absurd he (by decide)
private theorem exists_852 (_ : Even 852) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 852 = a + b :=
  ⟨9, 843, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 281, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_853 (he : Even 853) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 853 = a + b :=
  absurd he (by decide)
private theorem exists_854 (_ : Even 854) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 854 = a + b :=
  ⟨39, 815, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, ⟨5, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_855 (he : Even 855) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 855 = a + b :=
  absurd he (by decide)
private theorem exists_856 (_ : Even 856) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 856 = a + b :=
  ⟨14, 842, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 421, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_857 (he : Even 857) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 857 = a + b :=
  absurd he (by decide)
private theorem exists_858 (_ : Even 858) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 858 = a + b :=
  ⟨9, 849, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_859 (he : Even 859) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 859 = a + b :=
  absurd he (by decide)
private theorem exists_860 (_ : Even 860) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 860 = a + b :=
  ⟨9, 851, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_861 (he : Even 861) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 861 = a + b :=
  absurd he (by decide)
private theorem exists_862 (_ : Even 862) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 862 = a + b :=
  ⟨21, 841, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨29, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_863 (he : Even 863) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 863 = a + b :=
  absurd he (by decide)
private theorem exists_864 (_ : Even 864) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 864 = a + b :=
  ⟨15, 849, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 283, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_865 (he : Even 865) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 865 = a + b :=
  absurd he (by decide)
private theorem exists_866 (_ : Even 866) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 866 = a + b :=
  ⟨4, 862, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 431, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_867 (he : Even 867) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 867 = a + b :=
  absurd he (by decide)
private theorem exists_868 (_ : Even 868) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 868 = a + b :=
  ⟨6, 862, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 431, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_869 (he : Even 869) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 869 = a + b :=
  absurd he (by decide)
private theorem exists_870 (_ : Even 870) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 870 = a + b :=
  ⟨4, 866, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 433, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_871 (he : Even 871) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 871 = a + b :=
  absurd he (by decide)
private theorem exists_872 (_ : Even 872) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 872 = a + b :=
  ⟨6, 866, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 433, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_873 (he : Even 873) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 873 = a + b :=
  absurd he (by decide)
private theorem exists_874 (_ : Even 874) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 874 = a + b :=
  ⟨9, 865, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_875 (he : Even 875) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 875 = a + b :=
  absurd he (by decide)
private theorem exists_876 (_ : Even 876) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 876 = a + b :=
  ⟨10, 866, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 433, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_877 (he : Even 877) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 877 = a + b :=
  absurd he (by decide)
private theorem exists_878 (_ : Even 878) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 878 = a + b :=
  ⟨9, 869, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_879 (he : Even 879) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 879 = a + b :=
  absurd he (by decide)
private theorem exists_880 (_ : Even 880) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 880 = a + b :=
  ⟨9, 871, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_881 (he : Even 881) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 881 = a + b :=
  absurd he (by decide)
private theorem exists_882 (_ : Even 882) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 882 = a + b :=
  ⟨4, 878, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 439, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_883 (he : Even 883) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 883 = a + b :=
  absurd he (by decide)
private theorem exists_884 (_ : Even 884) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 884 = a + b :=
  ⟨6, 878, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 439, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_885 (he : Even 885) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 885 = a + b :=
  absurd he (by decide)
private theorem exists_886 (_ : Even 886) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 886 = a + b :=
  ⟨15, 871, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨13, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_887 (he : Even 887) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 887 = a + b :=
  absurd he (by decide)
private theorem exists_888 (_ : Even 888) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 888 = a + b :=
  ⟨9, 879, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_889 (he : Even 889) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 889 = a + b :=
  absurd he (by decide)
private theorem exists_890 (_ : Even 890) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 890 = a + b :=
  ⟨4, 886, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 443, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_891 (he : Even 891) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 891 = a + b :=
  absurd he (by decide)
private theorem exists_892 (_ : Even 892) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 892 = a + b :=
  ⟨6, 886, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 443, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_893 (he : Even 893) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 893 = a + b :=
  absurd he (by decide)
private theorem exists_894 (_ : Even 894) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 894 = a + b :=
  ⟨15, 879, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_895 (he : Even 895) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 895 = a + b :=
  absurd he (by decide)
private theorem exists_896 (_ : Even 896) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 896 = a + b :=
  ⟨10, 886, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 443, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_897 (he : Even 897) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 897 = a + b :=
  absurd he (by decide)
private theorem exists_898 (_ : Even 898) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 898 = a + b :=
  ⟨9, 889, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_899 (he : Even 899) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 899 = a + b :=
  absurd he (by decide)
private theorem exists_900 (_ : Even 900) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 900 = a + b :=
  ⟨14, 886, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 443, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_901 (he : Even 901) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 901 = a + b :=
  absurd he (by decide)
private theorem exists_902 (_ : Even 902) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 902 = a + b :=
  ⟨4, 898, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 449, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_903 (he : Even 903) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 903 = a + b :=
  absurd he (by decide)
private theorem exists_904 (_ : Even 904) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 904 = a + b :=
  ⟨6, 898, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 449, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_905 (he : Even 905) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 905 = a + b :=
  absurd he (by decide)
private theorem exists_906 (_ : Even 906) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 906 = a + b :=
  ⟨35, 871, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_907 (he : Even 907) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 907 = a + b :=
  absurd he (by decide)
private theorem exists_908 (_ : Even 908) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 908 = a + b :=
  ⟨9, 899, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨29, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_909 (he : Even 909) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 909 = a + b :=
  absurd he (by decide)
private theorem exists_910 (_ : Even 910) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 910 = a + b :=
  ⟨9, 901, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_911 (he : Even 911) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 911 = a + b :=
  absurd he (by decide)
private theorem exists_912 (_ : Even 912) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 912 = a + b :=
  ⟨14, 898, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 449, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_913 (he : Even 913) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 913 = a + b :=
  absurd he (by decide)
private theorem exists_914 (_ : Even 914) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 914 = a + b :=
  ⟨9, 905, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_915 (he : Even 915) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 915 = a + b :=
  absurd he (by decide)
private theorem exists_916 (_ : Even 916) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 916 = a + b :=
  ⟨15, 901, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨17, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_917 (he : Even 917) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 917 = a + b :=
  absurd he (by decide)
private theorem exists_918 (_ : Even 918) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 918 = a + b :=
  ⟨4, 914, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 457, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_919 (he : Even 919) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 919 = a + b :=
  absurd he (by decide)
private theorem exists_920 (_ : Even 920) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 920 = a + b :=
  ⟨6, 914, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 457, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_921 (he : Even 921) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 921 = a + b :=
  absurd he (by decide)
private theorem exists_922 (_ : Even 922) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 922 = a + b :=
  ⟨9, 913, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_923 (he : Even 923) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 923 = a + b :=
  absurd he (by decide)
private theorem exists_924 (_ : Even 924) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 924 = a + b :=
  ⟨10, 914, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 457, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_925 (he : Even 925) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 925 = a + b :=
  absurd he (by decide)
private theorem exists_926 (_ : Even 926) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 926 = a + b :=
  ⟨4, 922, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 461, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_927 (he : Even 927) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 927 = a + b :=
  absurd he (by decide)
private theorem exists_928 (_ : Even 928) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 928 = a + b :=
  ⟨6, 922, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 461, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_929 (he : Even 929) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 929 = a + b :=
  absurd he (by decide)
private theorem exists_930 (_ : Even 930) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 930 = a + b :=
  ⟨4, 926, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 463, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_931 (he : Even 931) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 931 = a + b :=
  absurd he (by decide)
private theorem exists_932 (_ : Even 932) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 932 = a + b :=
  ⟨6, 926, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 463, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_933 (he : Even 933) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 933 = a + b :=
  absurd he (by decide)
private theorem exists_934 (_ : Even 934) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 934 = a + b :=
  ⟨21, 913, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_935 (he : Even 935) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 935 = a + b :=
  absurd he (by decide)
private theorem exists_936 (_ : Even 936) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 936 = a + b :=
  ⟨10, 926, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 463, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_937 (he : Even 937) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 937 = a + b :=
  absurd he (by decide)
private theorem exists_938 (_ : Even 938) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 938 = a + b :=
  ⟨4, 934, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 467, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_939 (he : Even 939) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 939 = a + b :=
  absurd he (by decide)
private theorem exists_940 (_ : Even 940) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 940 = a + b :=
  ⟨6, 934, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 467, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_941 (he : Even 941) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 941 = a + b :=
  absurd he (by decide)
private theorem exists_942 (_ : Even 942) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 942 = a + b :=
  ⟨9, 933, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 311, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_943 (he : Even 943) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 943 = a + b :=
  absurd he (by decide)
private theorem exists_944 (_ : Even 944) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 944 = a + b :=
  ⟨10, 934, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 467, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_945 (he : Even 945) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 945 = a + b :=
  absurd he (by decide)
private theorem exists_946 (_ : Even 946) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 946 = a + b :=
  ⟨25, 921, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 307, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_947 (he : Even 947) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 947 = a + b :=
  absurd he (by decide)
private theorem exists_948 (_ : Even 948) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 948 = a + b :=
  ⟨9, 939, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_949 (he : Even 949) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 949 = a + b :=
  absurd he (by decide)
private theorem exists_950 (_ : Even 950) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 950 = a + b :=
  ⟨33, 917, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_951 (he : Even 951) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 951 = a + b :=
  absurd he (by decide)
private theorem exists_952 (_ : Even 952) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 952 = a + b :=
  ⟨9, 943, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_953 (he : Even 953) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 953 = a + b :=
  absurd he (by decide)
private theorem exists_954 (_ : Even 954) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 954 = a + b :=
  ⟨15, 939, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_955 (he : Even 955) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 955 = a + b :=
  absurd he (by decide)
private theorem exists_956 (_ : Even 956) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 956 = a + b :=
  ⟨22, 934, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 467, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_957 (he : Even 957) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 957 = a + b :=
  absurd he (by decide)
private theorem exists_958 (_ : Even 958) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 958 = a + b :=
  ⟨9, 949, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_959 (he : Even 959) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 959 = a + b :=
  absurd he (by decide)
private theorem exists_960 (_ : Even 960) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 960 = a + b :=
  ⟨9, 951, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 317, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_961 (he : Even 961) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 961 = a + b :=
  absurd he (by decide)
private theorem exists_962 (_ : Even 962) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 962 = a + b :=
  ⟨4, 958, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 479, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_963 (he : Even 963) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 963 = a + b :=
  absurd he (by decide)
private theorem exists_964 (_ : Even 964) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 964 = a + b :=
  ⟨6, 958, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 479, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_965 (he : Even 965) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 965 = a + b :=
  absurd he (by decide)
private theorem exists_966 (_ : Even 966) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 966 = a + b :=
  ⟨15, 951, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 317, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_967 (he : Even 967) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 967 = a + b :=
  absurd he (by decide)
private theorem exists_968 (_ : Even 968) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 968 = a + b :=
  ⟨9, 959, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_969 (he : Even 969) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 969 = a + b :=
  absurd he (by decide)
private theorem exists_970 (_ : Even 970) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 970 = a + b :=
  ⟨9, 961, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_971 (he : Even 971) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 971 = a + b :=
  absurd he (by decide)
private theorem exists_972 (_ : Even 972) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 972 = a + b :=
  ⟨14, 958, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 479, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_973 (he : Even 973) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 973 = a + b :=
  absurd he (by decide)
private theorem exists_974 (_ : Even 974) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 974 = a + b :=
  ⟨9, 965, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_975 (he : Even 975) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 975 = a + b :=
  absurd he (by decide)
private theorem exists_976 (_ : Even 976) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 976 = a + b :=
  ⟨15, 961, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_977 (he : Even 977) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 977 = a + b :=
  absurd he (by decide)
private theorem exists_978 (_ : Even 978) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 978 = a + b :=
  ⟨4, 974, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 487, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_979 (he : Even 979) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 979 = a + b :=
  absurd he (by decide)
private theorem exists_980 (_ : Even 980) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 980 = a + b :=
  ⟨6, 974, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 487, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_981 (he : Even 981) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 981 = a + b :=
  absurd he (by decide)
private theorem exists_982 (_ : Even 982) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 982 = a + b :=
  ⟨9, 973, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_983 (he : Even 983) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 983 = a + b :=
  absurd he (by decide)
private theorem exists_984 (_ : Even 984) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 984 = a + b :=
  ⟨10, 974, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 487, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_985 (he : Even 985) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 985 = a + b :=
  absurd he (by decide)
private theorem exists_986 (_ : Even 986) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 986 = a + b :=
  ⟨4, 982, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 491, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_987 (he : Even 987) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 987 = a + b :=
  absurd he (by decide)
private theorem exists_988 (_ : Even 988) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 988 = a + b :=
  ⟨6, 982, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 491, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_989 (he : Even 989) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 989 = a + b :=
  absurd he (by decide)
private theorem exists_990 (_ : Even 990) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 990 = a + b :=
  ⟨25, 965, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_991 (he : Even 991) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 991 = a + b :=
  absurd he (by decide)
private theorem exists_992 (_ : Even 992) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 992 = a + b :=
  ⟨10, 982, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 491, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_993 (he : Even 993) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 993 = a + b :=
  absurd he (by decide)
private theorem exists_994 (_ : Even 994) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 994 = a + b :=
  ⟨9, 985, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_995 (he : Even 995) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 995 = a + b :=
  absurd he (by decide)
private theorem exists_996 (_ : Even 996) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 996 = a + b :=
  ⟨14, 982, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 491, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_997 (he : Even 997) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 997 = a + b :=
  absurd he (by decide)
private theorem exists_998 (_ : Even 998) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 998 = a + b :=
  ⟨9, 989, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_999 (he : Even 999) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 999 = a + b :=
  absurd he (by decide)
private theorem exists_1000 (_ : Even 1000) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1000 = a + b :=
  ⟨15, 985, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1001 (he : Even 1001) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1001 = a + b :=
  absurd he (by decide)
private theorem exists_1002 (_ : Even 1002) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1002 = a + b :=
  ⟨4, 998, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 499, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1003 (he : Even 1003) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1003 = a + b :=
  absurd he (by decide)
private theorem exists_1004 (_ : Even 1004) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1004 = a + b :=
  ⟨6, 998, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 499, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1005 (he : Even 1005) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1005 = a + b :=
  absurd he (by decide)
private theorem exists_1006 (_ : Even 1006) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1006 = a + b :=
  ⟨21, 985, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1007 (he : Even 1007) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1007 = a + b :=
  absurd he (by decide)
private theorem exists_1008 (_ : Even 1008) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1008 = a + b :=
  ⟨10, 998, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 499, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1009 (he : Even 1009) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1009 = a + b :=
  absurd he (by decide)
private theorem exists_1010 (_ : Even 1010) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1010 = a + b :=
  ⟨4, 1006, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 503, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1011 (he : Even 1011) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1011 = a + b :=
  absurd he (by decide)
private theorem exists_1012 (_ : Even 1012) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1012 = a + b :=
  ⟨6, 1006, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 503, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1013 (he : Even 1013) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1013 = a + b :=
  absurd he (by decide)
private theorem exists_1014 (_ : Even 1014) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1014 = a + b :=
  ⟨21, 993, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 331, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1015 (he : Even 1015) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1015 = a + b :=
  absurd he (by decide)
private theorem exists_1016 (_ : Even 1016) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1016 = a + b :=
  ⟨9, 1007, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1017 (he : Even 1017) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1017 = a + b :=
  absurd he (by decide)
private theorem exists_1018 (_ : Even 1018) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1018 = a + b :=
  ⟨15, 1003, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1019 (he : Even 1019) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1019 = a + b :=
  absurd he (by decide)
private theorem exists_1020 (_ : Even 1020) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1020 = a + b :=
  ⟨9, 1011, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 337, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1021 (he : Even 1021) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1021 = a + b :=
  absurd he (by decide)
private theorem exists_1022 (_ : Even 1022) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1022 = a + b :=
  ⟨4, 1018, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1023 (he : Even 1023) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1023 = a + b :=
  absurd he (by decide)
private theorem exists_1024 (_ : Even 1024) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1024 = a + b :=
  ⟨6, 1018, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1025 (he : Even 1025) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1025 = a + b :=
  absurd he (by decide)
private theorem exists_1026 (_ : Even 1026) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1026 = a + b :=
  ⟨15, 1011, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 337, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1027 (he : Even 1027) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1027 = a + b :=
  absurd he (by decide)
private theorem exists_1028 (_ : Even 1028) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1028 = a + b :=
  ⟨10, 1018, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1029 (he : Even 1029) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1029 = a + b :=
  absurd he (by decide)
private theorem exists_1030 (_ : Even 1030) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1030 = a + b :=
  ⟨35, 995, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1031 (he : Even 1031) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1031 = a + b :=
  absurd he (by decide)
private theorem exists_1032 (_ : Even 1032) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1032 = a + b :=
  ⟨14, 1018, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1033 (he : Even 1033) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1033 = a + b :=
  absurd he (by decide)
private theorem exists_1034 (_ : Even 1034) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1034 = a + b :=
  ⟨39, 995, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, ⟨5, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1035 (he : Even 1035) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1035 = a + b :=
  absurd he (by decide)
private theorem exists_1036 (_ : Even 1036) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1036 = a + b :=
  ⟨9, 1027, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1037 (he : Even 1037) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1037 = a + b :=
  absurd he (by decide)
private theorem exists_1038 (_ : Even 1038) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1038 = a + b :=
  ⟨35, 1003, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1039 (he : Even 1039) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1039 = a + b :=
  absurd he (by decide)
private theorem exists_1040 (_ : Even 1040) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1040 = a + b :=
  ⟨22, 1018, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1041 (he : Even 1041) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1041 = a + b :=
  absurd he (by decide)
private theorem exists_1042 (_ : Even 1042) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1042 = a + b :=
  ⟨15, 1027, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1043 (he : Even 1043) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1043 = a + b :=
  absurd he (by decide)
private theorem exists_1044 (_ : Even 1044) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1044 = a + b :=
  ⟨26, 1018, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨2, 509, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1045 (he : Even 1045) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1045 = a + b :=
  absurd he (by decide)
private theorem exists_1046 (_ : Even 1046) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1046 = a + b :=
  ⟨4, 1042, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 521, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1047 (he : Even 1047) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1047 = a + b :=
  absurd he (by decide)
private theorem exists_1048 (_ : Even 1048) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1048 = a + b :=
  ⟨6, 1042, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 521, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1049 (he : Even 1049) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1049 = a + b :=
  absurd he (by decide)
private theorem exists_1050 (_ : Even 1050) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1050 = a + b :=
  ⟨4, 1046, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 523, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1051 (he : Even 1051) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1051 = a + b :=
  absurd he (by decide)
private theorem exists_1052 (_ : Even 1052) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1052 = a + b :=
  ⟨6, 1046, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 523, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1053 (he : Even 1053) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1053 = a + b :=
  absurd he (by decide)
private theorem exists_1054 (_ : Even 1054) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1054 = a + b :=
  ⟨51, 1003, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1055 (he : Even 1055) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1055 = a + b :=
  absurd he (by decide)
private theorem exists_1056 (_ : Even 1056) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1056 = a + b :=
  ⟨9, 1047, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 349, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1057 (he : Even 1057) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1057 = a + b :=
  absurd he (by decide)
private theorem exists_1058 (_ : Even 1058) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1058 = a + b :=
  ⟨15, 1043, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1059 (he : Even 1059) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1059 = a + b :=
  absurd he (by decide)
private theorem exists_1060 (_ : Even 1060) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1060 = a + b :=
  ⟨14, 1046, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 523, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1061 (he : Even 1061) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1061 = a + b :=
  absurd he (by decide)
private theorem exists_1062 (_ : Even 1062) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1062 = a + b :=
  ⟨15, 1047, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 349, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1063 (he : Even 1063) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1063 = a + b :=
  absurd he (by decide)
private theorem exists_1064 (_ : Even 1064) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1064 = a + b :=
  ⟨9, 1055, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1065 (he : Even 1065) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1065 = a + b :=
  absurd he (by decide)
private theorem exists_1066 (_ : Even 1066) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1066 = a + b :=
  ⟨9, 1057, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1067 (he : Even 1067) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1067 = a + b :=
  absurd he (by decide)
private theorem exists_1068 (_ : Even 1068) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1068 = a + b :=
  ⟨9, 1059, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 353, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_1069 (he : Even 1069) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1069 = a + b :=
  absurd he (by decide)
private theorem exists_1070 (_ : Even 1070) : ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ 1070 = a + b :=
  ⟨15, 1055, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_771_790 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 790) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_771 he
  · exact exists_772 he
  · exact exists_773 he
  · exact exists_774 he
  · exact exists_775 he
  · exact exists_776 he
  · exact exists_777 he
  · exact exists_778 he
  · exact exists_779 he
  · exact exists_780 he
  · exact exists_781 he
  · exact exists_782 he
  · exact exists_783 he
  · exact exists_784 he
  · exact exists_785 he
  · exact exists_786 he
  · exact exists_787 he
  · exact exists_788 he
  · exact exists_789 he
  · exact exists_790 he
private theorem exists_block_791_810 (n : ℕ) (hlo : 791 ≤ n) (hhi : n ≤ 810) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_791 he
  · exact exists_792 he
  · exact exists_793 he
  · exact exists_794 he
  · exact exists_795 he
  · exact exists_796 he
  · exact exists_797 he
  · exact exists_798 he
  · exact exists_799 he
  · exact exists_800 he
  · exact exists_801 he
  · exact exists_802 he
  · exact exists_803 he
  · exact exists_804 he
  · exact exists_805 he
  · exact exists_806 he
  · exact exists_807 he
  · exact exists_808 he
  · exact exists_809 he
  · exact exists_810 he
private theorem exists_block_811_830 (n : ℕ) (hlo : 811 ≤ n) (hhi : n ≤ 830) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_811 he
  · exact exists_812 he
  · exact exists_813 he
  · exact exists_814 he
  · exact exists_815 he
  · exact exists_816 he
  · exact exists_817 he
  · exact exists_818 he
  · exact exists_819 he
  · exact exists_820 he
  · exact exists_821 he
  · exact exists_822 he
  · exact exists_823 he
  · exact exists_824 he
  · exact exists_825 he
  · exact exists_826 he
  · exact exists_827 he
  · exact exists_828 he
  · exact exists_829 he
  · exact exists_830 he
private theorem exists_block_831_850 (n : ℕ) (hlo : 831 ≤ n) (hhi : n ≤ 850) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_831 he
  · exact exists_832 he
  · exact exists_833 he
  · exact exists_834 he
  · exact exists_835 he
  · exact exists_836 he
  · exact exists_837 he
  · exact exists_838 he
  · exact exists_839 he
  · exact exists_840 he
  · exact exists_841 he
  · exact exists_842 he
  · exact exists_843 he
  · exact exists_844 he
  · exact exists_845 he
  · exact exists_846 he
  · exact exists_847 he
  · exact exists_848 he
  · exact exists_849 he
  · exact exists_850 he
private theorem exists_block_851_870 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 870) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_851 he
  · exact exists_852 he
  · exact exists_853 he
  · exact exists_854 he
  · exact exists_855 he
  · exact exists_856 he
  · exact exists_857 he
  · exact exists_858 he
  · exact exists_859 he
  · exact exists_860 he
  · exact exists_861 he
  · exact exists_862 he
  · exact exists_863 he
  · exact exists_864 he
  · exact exists_865 he
  · exact exists_866 he
  · exact exists_867 he
  · exact exists_868 he
  · exact exists_869 he
  · exact exists_870 he
private theorem exists_block_871_890 (n : ℕ) (hlo : 871 ≤ n) (hhi : n ≤ 890) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_871 he
  · exact exists_872 he
  · exact exists_873 he
  · exact exists_874 he
  · exact exists_875 he
  · exact exists_876 he
  · exact exists_877 he
  · exact exists_878 he
  · exact exists_879 he
  · exact exists_880 he
  · exact exists_881 he
  · exact exists_882 he
  · exact exists_883 he
  · exact exists_884 he
  · exact exists_885 he
  · exact exists_886 he
  · exact exists_887 he
  · exact exists_888 he
  · exact exists_889 he
  · exact exists_890 he
private theorem exists_block_891_910 (n : ℕ) (hlo : 891 ≤ n) (hhi : n ≤ 910) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_891 he
  · exact exists_892 he
  · exact exists_893 he
  · exact exists_894 he
  · exact exists_895 he
  · exact exists_896 he
  · exact exists_897 he
  · exact exists_898 he
  · exact exists_899 he
  · exact exists_900 he
  · exact exists_901 he
  · exact exists_902 he
  · exact exists_903 he
  · exact exists_904 he
  · exact exists_905 he
  · exact exists_906 he
  · exact exists_907 he
  · exact exists_908 he
  · exact exists_909 he
  · exact exists_910 he
private theorem exists_block_911_930 (n : ℕ) (hlo : 911 ≤ n) (hhi : n ≤ 930) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_911 he
  · exact exists_912 he
  · exact exists_913 he
  · exact exists_914 he
  · exact exists_915 he
  · exact exists_916 he
  · exact exists_917 he
  · exact exists_918 he
  · exact exists_919 he
  · exact exists_920 he
  · exact exists_921 he
  · exact exists_922 he
  · exact exists_923 he
  · exact exists_924 he
  · exact exists_925 he
  · exact exists_926 he
  · exact exists_927 he
  · exact exists_928 he
  · exact exists_929 he
  · exact exists_930 he
private theorem exists_block_931_950 (n : ℕ) (hlo : 931 ≤ n) (hhi : n ≤ 950) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_931 he
  · exact exists_932 he
  · exact exists_933 he
  · exact exists_934 he
  · exact exists_935 he
  · exact exists_936 he
  · exact exists_937 he
  · exact exists_938 he
  · exact exists_939 he
  · exact exists_940 he
  · exact exists_941 he
  · exact exists_942 he
  · exact exists_943 he
  · exact exists_944 he
  · exact exists_945 he
  · exact exists_946 he
  · exact exists_947 he
  · exact exists_948 he
  · exact exists_949 he
  · exact exists_950 he
private theorem exists_block_951_970 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 970) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_951 he
  · exact exists_952 he
  · exact exists_953 he
  · exact exists_954 he
  · exact exists_955 he
  · exact exists_956 he
  · exact exists_957 he
  · exact exists_958 he
  · exact exists_959 he
  · exact exists_960 he
  · exact exists_961 he
  · exact exists_962 he
  · exact exists_963 he
  · exact exists_964 he
  · exact exists_965 he
  · exact exists_966 he
  · exact exists_967 he
  · exact exists_968 he
  · exact exists_969 he
  · exact exists_970 he
private theorem exists_block_971_990 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 990) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_971 he
  · exact exists_972 he
  · exact exists_973 he
  · exact exists_974 he
  · exact exists_975 he
  · exact exists_976 he
  · exact exists_977 he
  · exact exists_978 he
  · exact exists_979 he
  · exact exists_980 he
  · exact exists_981 he
  · exact exists_982 he
  · exact exists_983 he
  · exact exists_984 he
  · exact exists_985 he
  · exact exists_986 he
  · exact exists_987 he
  · exact exists_988 he
  · exact exists_989 he
  · exact exists_990 he
private theorem exists_block_991_1010 (n : ℕ) (hlo : 991 ≤ n) (hhi : n ≤ 1010) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_991 he
  · exact exists_992 he
  · exact exists_993 he
  · exact exists_994 he
  · exact exists_995 he
  · exact exists_996 he
  · exact exists_997 he
  · exact exists_998 he
  · exact exists_999 he
  · exact exists_1000 he
  · exact exists_1001 he
  · exact exists_1002 he
  · exact exists_1003 he
  · exact exists_1004 he
  · exact exists_1005 he
  · exact exists_1006 he
  · exact exists_1007 he
  · exact exists_1008 he
  · exact exists_1009 he
  · exact exists_1010 he
private theorem exists_block_1011_1030 (n : ℕ) (hlo : 1011 ≤ n) (hhi : n ≤ 1030) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_1011 he
  · exact exists_1012 he
  · exact exists_1013 he
  · exact exists_1014 he
  · exact exists_1015 he
  · exact exists_1016 he
  · exact exists_1017 he
  · exact exists_1018 he
  · exact exists_1019 he
  · exact exists_1020 he
  · exact exists_1021 he
  · exact exists_1022 he
  · exact exists_1023 he
  · exact exists_1024 he
  · exact exists_1025 he
  · exact exists_1026 he
  · exact exists_1027 he
  · exact exists_1028 he
  · exact exists_1029 he
  · exact exists_1030 he
private theorem exists_block_1031_1050 (n : ℕ) (hlo : 1031 ≤ n) (hhi : n ≤ 1050) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_1031 he
  · exact exists_1032 he
  · exact exists_1033 he
  · exact exists_1034 he
  · exact exists_1035 he
  · exact exists_1036 he
  · exact exists_1037 he
  · exact exists_1038 he
  · exact exists_1039 he
  · exact exists_1040 he
  · exact exists_1041 he
  · exact exists_1042 he
  · exact exists_1043 he
  · exact exists_1044 he
  · exact exists_1045 he
  · exact exists_1046 he
  · exact exists_1047 he
  · exact exists_1048 he
  · exact exists_1049 he
  · exact exists_1050 he
private theorem exists_block_1051_1070 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1070) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_1051 he
  · exact exists_1052 he
  · exact exists_1053 he
  · exact exists_1054 he
  · exact exists_1055 he
  · exact exists_1056 he
  · exact exists_1057 he
  · exact exists_1058 he
  · exact exists_1059 he
  · exact exists_1060 he
  · exact exists_1061 he
  · exact exists_1062 he
  · exact exists_1063 he
  · exact exists_1064 he
  · exact exists_1065 he
  · exact exists_1066 he
  · exact exists_1067 he
  · exact exists_1068 he
  · exact exists_1069 he
  · exact exists_1070 he

private theorem exists_of_range (n : ℕ) (hn : 770 < n) (hN : n ≤ 1070) (he : Even n) :
    ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b := by
  rcases Nat.lt_or_ge n 791 with h791 | h791
  · exact exists_block_771_790 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h791) he
  rcases Nat.lt_or_ge n 811 with h811 | h811
  · exact exists_block_791_810 n h791 (Nat.lt_succ_iff.mp h811) he
  rcases Nat.lt_or_ge n 831 with h831 | h831
  · exact exists_block_811_830 n h811 (Nat.lt_succ_iff.mp h831) he
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact exists_block_831_850 n h831 (Nat.lt_succ_iff.mp h851) he
  rcases Nat.lt_or_ge n 871 with h871 | h871
  · exact exists_block_851_870 n h851 (Nat.lt_succ_iff.mp h871) he
  rcases Nat.lt_or_ge n 891 with h891 | h891
  · exact exists_block_871_890 n h871 (Nat.lt_succ_iff.mp h891) he
  rcases Nat.lt_or_ge n 911 with h911 | h911
  · exact exists_block_891_910 n h891 (Nat.lt_succ_iff.mp h911) he
  rcases Nat.lt_or_ge n 931 with h931 | h931
  · exact exists_block_911_930 n h911 (Nat.lt_succ_iff.mp h931) he
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact exists_block_931_950 n h931 (Nat.lt_succ_iff.mp h951) he
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact exists_block_951_970 n h951 (Nat.lt_succ_iff.mp h971) he
  rcases Nat.lt_or_ge n 991 with h991 | h991
  · exact exists_block_971_990 n h971 (Nat.lt_succ_iff.mp h991) he
  rcases Nat.lt_or_ge n 1011 with h1011 | h1011
  · exact exists_block_991_1010 n h991 (Nat.lt_succ_iff.mp h1011) he
  rcases Nat.lt_or_ge n 1031 with h1031 | h1031
  · exact exists_block_1011_1030 n h1011 (Nat.lt_succ_iff.mp h1031) he
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact exists_block_1031_1050 n h1031 (Nat.lt_succ_iff.mp h1051) he
  exact exists_block_1051_1070 n h1051 hN he

def H1 : Prop :=
  ∀ n : ℕ, 770 < n → n ≤ 1070 → Even n → ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 1070 < n → OMA.S_oeis_a241535.IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, OMA.S_oeis_a241535.IsSemiprime a ∧ OMA.S_oeis_a241535.IsSemiprime b ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a241535_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hs he h22
  rcases Nat.lt_or_ge 1070 n with h | h
  · exact h2 n h hs he h22
  · exact h1 n hn h he

end OMA.R_oeis_a241535_R1_H2_R1_H2_R1_H2_R1
