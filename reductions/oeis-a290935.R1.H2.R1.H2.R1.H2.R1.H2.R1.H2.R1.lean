import OMAReductions.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a290935.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 870 (cases in [721, 870]). -/

namespace OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_721 : ∃ x y z w : ℕ, 2 * 721 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ x y z w : ℕ, 2 * 722 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 23, 30, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ x y z w : ℕ, 2 * 723 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 14, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ x y z w : ℕ, 2 * 724 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 32, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ x y z w : ℕ, 2 * 725 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 13, 21, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ x y z w : ℕ, 2 * 726 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 2, 2, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ x y z w : ℕ, 2 * 727 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 1, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ x y z w : ℕ, 2 * 728 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 14, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ x y z w : ℕ, 2 * 729 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 8, 37, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ x y z w : ℕ, 2 * 730 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 38, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ x y z w : ℕ, 2 * 731 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 30, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ x y z w : ℕ, 2 * 732 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 17, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ x y z w : ℕ, 2 * 733 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 25, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ x y z w : ℕ, 2 * 734 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 26, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ x y z w : ℕ, 2 * 735 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 37, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ x y z w : ℕ, 2 * 736 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 0, 37, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ x y z w : ℕ, 2 * 737 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 19, 33, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ x y z w : ℕ, 2 * 738 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 26, 20, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ x y z w : ℕ, 2 * 739 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 25, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ x y z w : ℕ, 2 * 740 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 21, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ x y z w : ℕ, 2 * 741 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 16, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ x y z w : ℕ, 2 * 742 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 34, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ x y z w : ℕ, 2 * 743 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 19, 33, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ x y z w : ℕ, 2 * 744 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 32, 20, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ x y z w : ℕ, 2 * 745 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 28, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ x y z w : ℕ, 2 * 746 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 22, 30, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ x y z w : ℕ, 2 * 747 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 34, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ x y z w : ℕ, 2 * 748 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 36, 2, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ x y z w : ℕ, 2 * 749 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 19, 33, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ x y z w : ℕ, 2 * 750 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 36, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ x y z w : ℕ, 2 * 751 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 38, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ x y z w : ℕ, 2 * 752 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 33, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ x y z w : ℕ, 2 * 753 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 23, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ x y z w : ℕ, 2 * 754 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ x y z w : ℕ, 2 * 755 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 13, 21, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ x y z w : ℕ, 2 * 756 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 0, 12, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ x y z w : ℕ, 2 * 757 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 33, 19, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ x y z w : ℕ, 2 * 758 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 28, 0, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ x y z w : ℕ, 2 * 759 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ x y z w : ℕ, 2 * 760 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ x y z w : ℕ, 2 * 761 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 25, 27, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ x y z w : ℕ, 2 * 762 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 24, 30, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ x y z w : ℕ, 2 * 763 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 26, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ x y z w : ℕ, 2 * 764 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 7, 18, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ x y z w : ℕ, 2 * 765 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 33, 9, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ x y z w : ℕ, 2 * 766 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 27, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ x y z w : ℕ, 2 * 767 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 25, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ x y z w : ℕ, 2 * 768 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 8, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ x y z w : ℕ, 2 * 769 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ x y z w : ℕ, 2 * 770 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 28, 9, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ x y z w : ℕ, 2 * 771 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 26, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ x y z w : ℕ, 2 * 772 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 12, 19, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ x y z w : ℕ, 2 * 773 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 15, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ x y z w : ℕ, 2 * 774 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 27, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ x y z w : ℕ, 2 * 775 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ x y z w : ℕ, 2 * 776 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 28, 21, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ x y z w : ℕ, 2 * 777 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 20, 23, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ x y z w : ℕ, 2 * 778 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 20, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ x y z w : ℕ, 2 * 779 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 10, 15, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ x y z w : ℕ, 2 * 780 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 6, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ x y z w : ℕ, 2 * 781 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 27, 28, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ x y z w : ℕ, 2 * 782 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 37, 0, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ x y z w : ℕ, 2 * 783 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 37, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ x y z w : ℕ, 2 * 784 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 36, 16, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ x y z w : ℕ, 2 * 785 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 39, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ x y z w : ℕ, 2 * 786 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 18, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ x y z w : ℕ, 2 * 787 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 33, 1, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ x y z w : ℕ, 2 * 788 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 14, 9, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ x y z w : ℕ, 2 * 789 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 28, 25, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ x y z w : ℕ, 2 * 790 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 28, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ x y z w : ℕ, 2 * 791 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 13, 33, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ x y z w : ℕ, 2 * 792 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 18, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ x y z w : ℕ, 2 * 793 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 9, 23, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ x y z w : ℕ, 2 * 794 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 17, 12, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ x y z w : ℕ, 2 * 795 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 37, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ x y z w : ℕ, 2 * 796 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 31, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ x y z w : ℕ, 2 * 797 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 15, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ x y z w : ℕ, 2 * 798 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 6, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ x y z w : ℕ, 2 * 799 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 19, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ x y z w : ℕ, 2 * 800 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 16, 36, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ x y z w : ℕ, 2 * 801 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ x y z w : ℕ, 2 * 802 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ x y z w : ℕ, 2 * 803 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 1, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ x y z w : ℕ, 2 * 804 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 15, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ x y z w : ℕ, 2 * 805 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 29, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ x y z w : ℕ, 2 * 806 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 27, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ x y z w : ℕ, 2 * 807 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 11, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ x y z w : ℕ, 2 * 808 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 32, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ x y z w : ℕ, 2 * 809 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 7, 27, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ x y z w : ℕ, 2 * 810 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 18, 36, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ x y z w : ℕ, 2 * 811 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 38, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ x y z w : ℕ, 2 * 812 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 23, 30, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ x y z w : ℕ, 2 * 813 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 20, 35, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ x y z w : ℕ, 2 * 814 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 12, 10, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ x y z w : ℕ, 2 * 815 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨7, 23, 27, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ x y z w : ℕ, 2 * 816 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 18, 3, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ x y z w : ℕ, 2 * 817 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 5, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ x y z w : ℕ, 2 * 818 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 1, 18, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ x y z w : ℕ, 2 * 819 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 30, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ x y z w : ℕ, 2 * 820 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 18, 28, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ x y z w : ℕ, 2 * 821 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 23, 12, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ x y z w : ℕ, 2 * 822 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 3, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ x y z w : ℕ, 2 * 823 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 27, 17, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ x y z w : ℕ, 2 * 824 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 25, 0, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ x y z w : ℕ, 2 * 825 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 16, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ x y z w : ℕ, 2 * 826 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 40, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ x y z w : ℕ, 2 * 827 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 30, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ x y z w : ℕ, 2 * 828 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 39, 6, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ x y z w : ℕ, 2 * 829 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 33, 20, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ x y z w : ℕ, 2 * 830 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 16, 6, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ x y z w : ℕ, 2 * 831 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 13, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ x y z w : ℕ, 2 * 832 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 19, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ x y z w : ℕ, 2 * 833 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 35, 0, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ x y z w : ℕ, 2 * 834 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 12, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ x y z w : ℕ, 2 * 835 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 17, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ x y z w : ℕ, 2 * 836 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 24, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ x y z w : ℕ, 2 * 837 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 24, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ x y z w : ℕ, 2 * 838 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 30, 26, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ x y z w : ℕ, 2 * 839 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 27, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ x y z w : ℕ, 2 * 840 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 12, 24, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ x y z w : ℕ, 2 * 841 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 29, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ x y z w : ℕ, 2 * 842 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 0, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ x y z w : ℕ, 2 * 843 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 38, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ x y z w : ℕ, 2 * 844 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 15, 38, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ x y z w : ℕ, 2 * 845 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 7, 39, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ x y z w : ℕ, 2 * 846 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ x y z w : ℕ, 2 * 847 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 37, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ x y z w : ℕ, 2 * 848 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 36, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ x y z w : ℕ, 2 * 849 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 21, 33, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ x y z w : ℕ, 2 * 850 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 10, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ x y z w : ℕ, 2 * 851 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 9, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ x y z w : ℕ, 2 * 852 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 38, 16, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ x y z w : ℕ, 2 * 853 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 16, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ x y z w : ℕ, 2 * 854 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 14, 12, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ x y z w : ℕ, 2 * 855 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 13, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ x y z w : ℕ, 2 * 856 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 38, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ x y z w : ℕ, 2 * 857 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 39, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ x y z w : ℕ, 2 * 858 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 28, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ x y z w : ℕ, 2 * 859 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 34, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ x y z w : ℕ, 2 * 860 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 14, 30, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ x y z w : ℕ, 2 * 861 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 5, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ x y z w : ℕ, 2 * 862 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 9, 38, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ x y z w : ℕ, 2 * 863 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 31, 18, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ x y z w : ℕ, 2 * 864 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 27, 18, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ x y z w : ℕ, 2 * 865 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 11, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ x y z w : ℕ, 2 * 866 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨6, 11, 30, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ x y z w : ℕ, 2 * 867 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ x y z w : ℕ, 2 * 868 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 41, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ x y z w : ℕ, 2 * 869 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 13, 27, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ x y z w : ℕ, 2 * 870 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 28, 28, 13, by norm_num, by norm_num, by norm_num⟩

private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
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
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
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
private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870

private theorem of_range (n : ℕ) (hlo : 721 ≤ n) (hN : n ≤ 870) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n hlo (Nat.lt_succ_iff.mp h746)
  rcases Nat.lt_or_ge n 771 with h771 | h771
  · exact block_746_770 n h746 (Nat.lt_succ_iff.mp h771)
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n h771 (Nat.lt_succ_iff.mp h796)
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821)
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846)
  exact block_846_870 n h846 hN

def H1 : Prop := ∀ n : ℕ, 720 < n → n ≤ 870 → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def H2 : Prop := ∀ n : ℕ, 870 < n → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 721 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 870
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
