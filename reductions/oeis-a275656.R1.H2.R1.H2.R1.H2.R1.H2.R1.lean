import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (h0 : 0 < 651) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 651 :=
  ⟨0, 0, 5, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (h0 : 0 < 652) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 652 :=
  ⟨0, 1, 5, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (h0 : 0 < 653) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 653 :=
  ⟨0, 2, 18, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (h0 : 0 < 654) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 654 :=
  ⟨0, 0, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (h0 : 0 < 655) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 655 :=
  ⟨0, 1, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (h0 : 0 < 656) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 656 :=
  ⟨1, 1, 9, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (h0 : 0 < 657) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 657 :=
  ⟨0, 0, 16, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (h0 : 0 < 658) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 658 :=
  ⟨0, 0, 9, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (h0 : 0 < 659) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 659 :=
  ⟨0, 1, 9, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (h0 : 0 < 660) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 660 :=
  ⟨0, 3, 5, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (h0 : 0 < 661) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 661 :=
  ⟨0, 2, 16, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (h0 : 0 < 662) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 662 :=
  ⟨0, 0, 6, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (h0 : 0 < 663) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 663 :=
  ⟨0, 1, 6, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (h0 : 0 < 664) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 664 :=
  ⟨1, 1, 8, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (h0 : 0 < 665) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 665 :=
  ⟨0, 4, 18, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (h0 : 0 < 666) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 666 :=
  ⟨0, 2, 6, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (h0 : 0 < 667) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 667 :=
  ⟨0, 0, 15, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (h0 : 0 < 668) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 668 :=
  ⟨0, 1, 15, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (h0 : 0 < 669) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 669 :=
  ⟨1, 1, 3, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (h0 : 0 < 670) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 670 :=
  ⟨0, 4, 13, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (h0 : 0 < 671) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 671 :=
  ⟨0, 2, 15, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (h0 : 0 < 672) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 672 :=
  ⟨2, 0, 4, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (h0 : 0 < 673) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 673 :=
  ⟨0, 4, 16, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (h0 : 0 < 674) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 674 :=
  ⟨0, 0, 12, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (h0 : 0 < 675) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 675 :=
  ⟨0, 0, 7, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (h0 : 0 < 676) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 676 :=
  ⟨0, 1, 7, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (h0 : 0 < 677) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 677 :=
  ⟨0, 0, 0, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (h0 : 0 < 678) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 678 :=
  ⟨0, 0, 1, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (h0 : 0 < 679) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 679 :=
  ⟨0, 1, 1, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (h0 : 0 < 680) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 680 :=
  ⟨1, 0, 0, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (h0 : 0 < 681) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 681 :=
  ⟨0, 0, 2, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (h0 : 0 < 682) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 682 :=
  ⟨0, 1, 2, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (h0 : 0 < 683) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 683 :=
  ⟨0, 3, 12, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (h0 : 0 < 684) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 684 :=
  ⟨0, 3, 7, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (h0 : 0 < 685) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 685 :=
  ⟨0, 2, 2, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (h0 : 0 < 686) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 686 :=
  ⟨0, 0, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (h0 : 0 < 687) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 687 :=
  ⟨0, 1, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (h0 : 0 < 688) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 688 :=
  ⟨1, 1, 1, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (h0 : 0 < 689) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 689 :=
  ⟨0, 12, 12, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (h0 : 0 < 690) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 690 :=
  ⟨0, 0, 8, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (h0 : 0 < 691) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 691 :=
  ⟨0, 1, 8, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (h0 : 0 < 692) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 692 :=
  ⟨0, 5, 15, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (h0 : 0 < 693) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 693 :=
  ⟨0, 0, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (h0 : 0 < 694) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 694 :=
  ⟨0, 1, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (h0 : 0 < 695) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 695 :=
  ⟨0, 3, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (h0 : 0 < 696) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 696 :=
  ⟨1, 0, 2, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (h0 : 0 < 697) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 697 :=
  ⟨0, 2, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (h0 : 0 < 698) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 698 :=
  ⟨0, 0, 11, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (h0 : 0 < 699) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 699 :=
  ⟨0, 0, 13, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (h0 : 0 < 700) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 700 :=
  ⟨0, 1, 13, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (h0 : 0 < 701) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 701 :=
  ⟨1, 0, 8, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (h0 : 0 < 702) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 702 :=
  ⟨0, 0, 5, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (h0 : 0 < 703) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 703 :=
  ⟨0, 1, 5, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (h0 : 0 < 704) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 704 :=
  ⟨2, 3, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (h0 : 0 < 705) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 705 :=
  ⟨0, 8, 8, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (h0 : 0 < 706) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 706 :=
  ⟨0, 2, 5, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (h0 : 0 < 707) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 707 :=
  ⟨0, 0, 9, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (h0 : 0 < 708) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 708 :=
  ⟨0, 1, 9, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (h0 : 0 < 709) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 709 :=
  ⟨0, 4, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (h0 : 0 < 710) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 710 :=
  ⟨0, 0, 15, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (h0 : 0 < 711) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 711 :=
  ⟨0, 1, 15, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (h0 : 0 < 712) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 712 :=
  ⟨1, 2, 2, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (h0 : 0 < 713) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 713 :=
  ⟨0, 0, 6, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (h0 : 0 < 714) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 714 :=
  ⟨0, 1, 6, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (h0 : 0 < 715) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 715 :=
  ⟨0, 4, 13, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (h0 : 0 < 716) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 716 :=
  ⟨0, 3, 9, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (h0 : 0 < 717) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 717 :=
  ⟨0, 2, 6, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (h0 : 0 < 718) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 718 :=
  ⟨0, 4, 5, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (h0 : 0 < 719) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 719 :=
  ⟨0, 3, 15, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (h0 : 0 < 720) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 720 :=
  ⟨1, 1, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (h0 : 0 < 721) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 721 :=
  ⟨0, 0, 12, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (h0 : 0 < 722) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 722 :=
  ⟨0, 1, 12, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (h0 : 0 < 723) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 723 :=
  ⟨0, 0, 19, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (h0 : 0 < 724) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 724 :=
  ⟨0, 1, 19, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (h0 : 0 < 725) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 725 :=
  ⟨0, 0, 18, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (h0 : 0 < 726) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 726 :=
  ⟨0, 0, 7, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (h0 : 0 < 727) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 727 :=
  ⟨0, 1, 7, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (h0 : 0 < 728) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 728 :=
  ⟨1, 0, 9, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (h0 : 0 < 729) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 729 :=
  ⟨0, 2, 18, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (h0 : 0 < 730) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 730 :=
  ⟨0, 0, 0, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (h0 : 0 < 731) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 731 :=
  ⟨0, 0, 1, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (h0 : 0 < 732) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 732 :=
  ⟨0, 1, 1, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (h0 : 0 < 733) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 733 :=
  ⟨1, 0, 0, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (h0 : 0 < 734) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 734 :=
  ⟨0, 0, 2, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (h0 : 0 < 735) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 735 :=
  ⟨0, 1, 2, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (h0 : 0 < 736) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 736 :=
  ⟨2, 0, 3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (h0 : 0 < 737) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 737 :=
  ⟨0, 4, 12, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (h0 : 0 < 738) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 738 :=
  ⟨0, 2, 2, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (h0 : 0 < 739) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 739 :=
  ⟨0, 0, 3, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (h0 : 0 < 740) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 740 :=
  ⟨0, 1, 3, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (h0 : 0 < 741) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 741 :=
  ⟨0, 0, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (h0 : 0 < 742) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 742 :=
  ⟨0, 1, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (h0 : 0 < 743) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 743 :=
  ⟨0, 2, 3, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (h0 : 0 < 744) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 744 :=
  ⟨1, 0, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (h0 : 0 < 745) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 745 :=
  ⟨0, 2, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (h0 : 0 < 746) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 746 :=
  ⟨0, 0, 4, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (h0 : 0 < 747) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 747 :=
  ⟨0, 0, 11, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (h0 : 0 < 748) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 748 :=
  ⟨0, 1, 11, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (h0 : 0 < 749) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 749 :=
  ⟨0, 6, 6, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (h0 : 0 < 750) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 750 :=
  ⟨0, 2, 4, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (h0 : 0 < 751) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 751 :=
  ⟨0, 2, 11, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (h0 : 0 < 752) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 752 :=
  ⟨1, 3, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (h0 : 0 < 753) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 753 :=
  ⟨1, 1, 2, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (h0 : 0 < 754) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 754 :=
  ⟨0, 8, 8, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (h0 : 0 < 755) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 755 :=
  ⟨0, 0, 5, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (h0 : 0 < 756) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 756 :=
  ⟨0, 1, 5, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (h0 : 0 < 757) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 757 :=
  ⟨0, 4, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (h0 : 0 < 758) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 758 :=
  ⟨0, 0, 9, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (h0 : 0 < 759) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 759 :=
  ⟨0, 1, 9, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (h0 : 0 < 760) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 760 :=
  ⟨1, 2, 4, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (h0 : 0 < 761) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 761 :=
  ⟨0, 6, 18, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (h0 : 0 < 762) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 762 :=
  ⟨0, 0, 19, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (h0 : 0 < 763) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 763 :=
  ⟨0, 1, 19, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (h0 : 0 < 764) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 764 :=
  ⟨0, 3, 5, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (h0 : 0 < 765) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 765 :=
  ⟨1, 0, 10, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (h0 : 0 < 766) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 766 :=
  ⟨0, 0, 6, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (h0 : 0 < 767) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 767 :=
  ⟨0, 1, 6, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (h0 : 0 < 768) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 768 :=
  ⟨3, 1, 1, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (h0 : 0 < 769) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 769 :=
  ⟨0, 16, 16, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (h0 : 0 < 770) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 770 :=
  ⟨0, 0, 12, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (h0 : 0 < 771) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 771 :=
  ⟨0, 1, 12, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (h0 : 0 < 772) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 772 :=
  ⟨0, 5, 11, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (h0 : 0 < 773) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 773 :=
  ⟨0, 0, 14, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (h0 : 0 < 774) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 774 :=
  ⟨0, 0, 17, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (h0 : 0 < 775) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 775 :=
  ⟨0, 1, 17, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (h0 : 0 < 776) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 776 :=
  ⟨1, 0, 7, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (h0 : 0 < 777) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 777 :=
  ⟨0, 0, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (h0 : 0 < 778) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 778 :=
  ⟨0, 1, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (h0 : 0 < 779) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 779 :=
  ⟨0, 0, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (h0 : 0 < 780) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 780 :=
  ⟨0, 1, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (h0 : 0 < 781) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 781 :=
  ⟨0, 2, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (h0 : 0 < 782) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 782 :=
  ⟨0, 3, 14, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (h0 : 0 < 783) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 783 :=
  ⟨0, 2, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (h0 : 0 < 784) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 784 :=
  ⟨1, 1, 5, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (h0 : 0 < 785) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 785 :=
  ⟨0, 0, 0, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (h0 : 0 < 786) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 786 :=
  ⟨0, 0, 1, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (h0 : 0 < 787) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 787 :=
  ⟨0, 1, 1, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (h0 : 0 < 788) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 788 :=
  ⟨0, 3, 7, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (h0 : 0 < 789) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 789 :=
  ⟨0, 0, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (h0 : 0 < 790) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 790 :=
  ⟨0, 1, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (h0 : 0 < 791) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 791 :=
  ⟨0, 5, 6, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (h0 : 0 < 792) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 792 :=
  ⟨1, 0, 1, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (h0 : 0 < 793) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 793 :=
  ⟨0, 2, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (h0 : 0 < 794) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 794 :=
  ⟨0, 0, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (h0 : 0 < 795) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 795 :=
  ⟨0, 0, 13, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (h0 : 0 < 796) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 796 :=
  ⟨0, 1, 13, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (h0 : 0 < 797) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 797 :=
  ⟨1, 0, 4, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (h0 : 0 < 798) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 798 :=
  ⟨0, 0, 11, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (h0 : 0 < 799) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 799 :=
  ⟨0, 1, 11, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (h0 : 0 < 800) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 800 :=
  ⟨2, 0, 0, 28, by norm_num, by norm_num, by norm_num⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 800 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1
