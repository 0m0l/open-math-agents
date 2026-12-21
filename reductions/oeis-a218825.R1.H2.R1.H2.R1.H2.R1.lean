import OMAReductions.R_oeis_a218825_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 649 < n ≤ 799 satisfies the leftover claim of oeis-a218825.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (499 < n ≤ 649).
  The leftover is every n > 799.
-/

namespace OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1

private theorem exists_650 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 650 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 651 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1297, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 652 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1289, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 653 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1259, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 654 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 655 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1303, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 656 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1277, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 657 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1291, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 658 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1229, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 659 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1307, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 660 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1237, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 661 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1307, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 662 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1289, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 663 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1321, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 664 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1321, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 665 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1291, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 666 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1327, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 667 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1319, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 668 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1301, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 669 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1327, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 670 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1301, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 671 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1303, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 672 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 673 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1307, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 674 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1321, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 675 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1231, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 676 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1229, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 677 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1279, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 678 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1297, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 679 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1283, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 680 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1321, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 681 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1303, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 682 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1289, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 683 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1327, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 684 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1201, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 685 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1091, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 686 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1297, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 687 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1279, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 688 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1301, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 689 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1319, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 690 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1297, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 691 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1367, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 692 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1277, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 693 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1327, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 694 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1381, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 695 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1187, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 696 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1381, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 697 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1307, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 698 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1381, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 699 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1303, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 700 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨857, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 701 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1367, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 702 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1399, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 703 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1319, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 704 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1381, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 705 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1303, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 706 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1217, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 707 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1399, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 708 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1381, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 709 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1019, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 710 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1409, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 711 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1399, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 712 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1409, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 713 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1367, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 714 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1423, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 715 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨983, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 716 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1427, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 717 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 718 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 719 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1427, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 720 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 721 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨743, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 722 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 723 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1439, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 724 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1061, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 725 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1427, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 726 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 727 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1439, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 728 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1451, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 729 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1447, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 730 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1301, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 731 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1451, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 732 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 733 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1459, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 734 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1373, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 735 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1327, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 736 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 737 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1439, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 738 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 739 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1439, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 740 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 741 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1279, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 742 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1097, 193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 743 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1481, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 744 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1483, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 745 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1451, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 746 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1487, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 747 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1471, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 748 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1409, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 749 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1471, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 750 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1493, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 751 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1439, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 752 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1493, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 753 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1499, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 754 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1181, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 755 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1487, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 756 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1297, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 757 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1499, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 758 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1511, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 759 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1483, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 760 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 761 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1487, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 762 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1249, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 763 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1319, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 764 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1481, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 765 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1423, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 766 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1493, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 767 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1499, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 768 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1489, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 769 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1283, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 770 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1493, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 771 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1531, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 772 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1289, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 773 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1523, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 774 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1543, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 775 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1523, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 776 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1277, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 777 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1549, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 778 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 779 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1483, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 780 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1553, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 781 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1487, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 782 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1559, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 783 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1483, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 784 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1553, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 785 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1531, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 786 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1567, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 787 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1567, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 788 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1553, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 789 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1567, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 790 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1433, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 791 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1571, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 792 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1549, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 793 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1571, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 794 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1583, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 795 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1531, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 796 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1289, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 797 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1583, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 798 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1429, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p q : ℕ, p + 2 * q + 1 = 2 * 799 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) :=
  ⟨1559, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_650_669 (n : ℕ) (hlo : 650 ≤ n) (hhi : n ≤ 669) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_650
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
private theorem exists_block_670_689 (n : ℕ) (hlo : 670 ≤ n) (hhi : n ≤ 689) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
private theorem exists_block_690_709 (n : ℕ) (hlo : 690 ≤ n) (hhi : n ≤ 709) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
private theorem exists_block_710_729 (n : ℕ) (hlo : 710 ≤ n) (hhi : n ≤ 729) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
private theorem exists_block_730_749 (n : ℕ) (hlo : 730 ≤ n) (hhi : n ≤ 749) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
private theorem exists_block_750_769 (n : ℕ) (hlo : 750 ≤ n) (hhi : n ≤ 769) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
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
private theorem exists_block_770_789 (n : ℕ) (hlo : 770 ≤ n) (hhi : n ≤ 789) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_770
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
private theorem exists_block_790_799 (n : ℕ) (hlo : 790 ≤ n) (hhi : n ≤ 799) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  interval_cases n
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799

private theorem exists_of_range (n : ℕ) (hn : 649 < n) (hN : n ≤ 799) :
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2) := by
  rcases Nat.lt_or_ge n 670 with h670 | h670
  · exact exists_block_650_669 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h670)
  rcases Nat.lt_or_ge n 690 with h690 | h690
  · exact exists_block_670_689 n h670 (Nat.lt_succ_iff.mp h690)
  rcases Nat.lt_or_ge n 710 with h710 | h710
  · exact exists_block_690_709 n h690 (Nat.lt_succ_iff.mp h710)
  rcases Nat.lt_or_ge n 730 with h730 | h730
  · exact exists_block_710_729 n h710 (Nat.lt_succ_iff.mp h730)
  rcases Nat.lt_or_ge n 750 with h750 | h750
  · exact exists_block_730_749 n h730 (Nat.lt_succ_iff.mp h750)
  rcases Nat.lt_or_ge n 770 with h770 | h770
  · exact exists_block_750_769 n h750 (Nat.lt_succ_iff.mp h770)
  rcases Nat.lt_or_ge n 790 with h790 | h790
  · exact exists_block_770_789 n h770 (Nat.lt_succ_iff.mp h790)
  exact exists_block_790_799 n h790 hN

def H1 : Prop :=
  ∀ n : ℕ, 649 < n → n ≤ 799 → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 799 < n → 8 < n → ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (p ^ 2 + 60 * q ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a218825_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 799 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a218825_R1_H2_R1_H2_R1_H2_R1
