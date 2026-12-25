import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1

private theorem exists_651 (he : Even 651) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 651 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 651 + 2 ∧ (p ≠ q ∨ (651 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 652 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 652 + 2 ∧ (p ≠ q ∨ (652 + 1).Prime)) :=
  Or.inl ⟨3, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (he : Even 653) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 653 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 653 + 2 ∧ (p ≠ q ∨ (653 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 654 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 654 + 2 ∧ (p ≠ q ∨ (654 + 1).Prime)) :=
  Or.inl ⟨3, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (he : Even 655) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 655 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 655 + 2 ∧ (p ≠ q ∨ (655 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 656 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 656 + 2 ∧ (p ≠ q ∨ (656 + 1).Prime)) :=
  Or.inl ⟨7, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 657 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 657 + 2 ∧ (p ≠ q ∨ (657 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 658 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 658 + 2 ∧ (p ≠ q ∨ (658 + 1).Prime)) :=
  Or.inl ⟨11, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 659 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 659 + 2 ∧ (p ≠ q ∨ (659 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 660 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 660 + 2 ∧ (p ≠ q ∨ (660 + 1).Prime)) :=
  Or.inl ⟨3, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (he : Even 661) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 661 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 661 + 2 ∧ (p ≠ q ∨ (661 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 662 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 662 + 2 ∧ (p ≠ q ∨ (662 + 1).Prime)) :=
  Or.inl ⟨5, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 663 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 663 + 2 ∧ (p ≠ q ∨ (663 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 664 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 664 + 2 ∧ (p ≠ q ∨ (664 + 1).Prime)) :=
  Or.inl ⟨3, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (he : Even 665) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 665 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 665 + 2 ∧ (p ≠ q ∨ (665 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 666 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 666 + 2 ∧ (p ≠ q ∨ (666 + 1).Prime)) :=
  Or.inl ⟨7, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : Even 667) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 667 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 667 + 2 ∧ (p ≠ q ∨ (667 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 668 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 668 + 2 ∧ (p ≠ q ∨ (668 + 1).Prime)) :=
  Or.inl ⟨11, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : Even 669) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 669 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 669 + 2 ∧ (p ≠ q ∨ (669 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 670 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 670 + 2 ∧ (p ≠ q ∨ (670 + 1).Prime)) :=
  Or.inl ⟨23, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : Even 671) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 671 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 671 + 2 ∧ (p ≠ q ∨ (671 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 672 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 672 + 2 ∧ (p ≠ q ∨ (672 + 1).Prime)) :=
  Or.inl ⟨19, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : Even 673) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 673 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 673 + 2 ∧ (p ≠ q ∨ (673 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 674 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 674 + 2 ∧ (p ≠ q ∨ (674 + 1).Prime)) :=
  Or.inl ⟨23, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : Even 675) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 675 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 675 + 2 ∧ (p ≠ q ∨ (675 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 676 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 676 + 2 ∧ (p ≠ q ∨ (676 + 1).Prime)) :=
  Or.inl ⟨47, 1307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : Even 677) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 677 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 677 + 2 ∧ (p ≠ q ∨ (677 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 678 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 678 + 2 ∧ (p ≠ q ∨ (678 + 1).Prime)) :=
  Or.inl ⟨31, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : Even 679) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 679 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 679 + 2 ∧ (p ≠ q ∨ (679 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 680 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 680 + 2 ∧ (p ≠ q ∨ (680 + 1).Prime)) :=
  Or.inl ⟨41, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (he : Even 681) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 681 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 681 + 2 ∧ (p ≠ q ∨ (681 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 682 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 682 + 2 ∧ (p ≠ q ∨ (682 + 1).Prime)) :=
  Or.inl ⟨5, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : Even 683) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 683 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 683 + 2 ∧ (p ≠ q ∨ (683 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 684 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 684 + 2 ∧ (p ≠ q ∨ (684 + 1).Prime)) :=
  Or.inl ⟨3, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (he : Even 685) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 685 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 685 + 2 ∧ (p ≠ q ∨ (685 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 686 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 686 + 2 ∧ (p ≠ q ∨ (686 + 1).Prime)) :=
  Or.inl ⟨7, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (he : Even 687) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 687 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 687 + 2 ∧ (p ≠ q ∨ (687 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 688 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 688 + 2 ∧ (p ≠ q ∨ (688 + 1).Prime)) :=
  Or.inl ⟨5, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : Even 689) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 689 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 689 + 2 ∧ (p ≠ q ∨ (689 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 690 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 690 + 2 ∧ (p ≠ q ∨ (690 + 1).Prime)) :=
  Or.inl ⟨61, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (he : Even 691) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 691 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 691 + 2 ∧ (p ≠ q ∨ (691 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 692 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 692 + 2 ∧ (p ≠ q ∨ (692 + 1).Prime)) :=
  Or.inl ⟨5, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : Even 693) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 693 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 693 + 2 ∧ (p ≠ q ∨ (693 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 694 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 694 + 2 ∧ (p ≠ q ∨ (694 + 1).Prime)) :=
  Or.inl ⟨17, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : Even 695) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 695 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 695 + 2 ∧ (p ≠ q ∨ (695 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 696 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 696 + 2 ∧ (p ≠ q ∨ (696 + 1).Prime)) :=
  Or.inl ⟨13, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : Even 697) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 697 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 697 + 2 ∧ (p ≠ q ∨ (697 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 698 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 698 + 2 ∧ (p ≠ q ∨ (698 + 1).Prime)) :=
  Or.inl ⟨17, 1381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : Even 699) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 699 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 699 + 2 ∧ (p ≠ q ∨ (699 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 700 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 700 + 2 ∧ (p ≠ q ∨ (700 + 1).Prime)) :=
  Or.inl ⟨3, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (he : Even 701) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 701 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 701 + 2 ∧ (p ≠ q ∨ (701 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 702 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 702 + 2 ∧ (p ≠ q ∨ (702 + 1).Prime)) :=
  Or.inl ⟨7, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (he : Even 703) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 703 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 703 + 2 ∧ (p ≠ q ∨ (703 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 704 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 704 + 2 ∧ (p ≠ q ∨ (704 + 1).Prime)) :=
  Or.inl ⟨11, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (he : Even 705) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 705 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 705 + 2 ∧ (p ≠ q ∨ (705 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 706 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 706 + 2 ∧ (p ≠ q ∨ (706 + 1).Prime)) :=
  Or.inl ⟨5, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (he : Even 707) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 707 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 707 + 2 ∧ (p ≠ q ∨ (707 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 708 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 708 + 2 ∧ (p ≠ q ∨ (708 + 1).Prime)) :=
  Or.inl ⟨19, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (he : Even 709) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 709 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 709 + 2 ∧ (p ≠ q ∨ (709 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 710 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 710 + 2 ∧ (p ≠ q ∨ (710 + 1).Prime)) :=
  Or.inl ⟨13, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (he : Even 711) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 711 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 711 + 2 ∧ (p ≠ q ∨ (711 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 712 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 712 + 2 ∧ (p ≠ q ∨ (712 + 1).Prime)) :=
  Or.inl ⟨3, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (he : Even 713) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 713 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 713 + 2 ∧ (p ≠ q ∨ (713 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 714 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 714 + 2 ∧ (p ≠ q ∨ (714 + 1).Prime)) :=
  Or.inl ⟨3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (he : Even 715) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 715 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 715 + 2 ∧ (p ≠ q ∨ (715 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 716 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 716 + 2 ∧ (p ≠ q ∨ (716 + 1).Prime)) :=
  Or.inl ⟨5, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (he : Even 717) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 717 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 717 + 2 ∧ (p ≠ q ∨ (717 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 718 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 718 + 2 ∧ (p ≠ q ∨ (718 + 1).Prime)) :=
  Or.inl ⟨5, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (he : Even 719) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 719 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 719 + 2 ∧ (p ≠ q ∨ (719 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 720 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 720 + 2 ∧ (p ≠ q ∨ (720 + 1).Prime)) :=
  Or.inl ⟨3, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (he : Even 721) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 721 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 721 + 2 ∧ (p ≠ q ∨ (721 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 722 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 722 + 2 ∧ (p ≠ q ∨ (722 + 1).Prime)) :=
  Or.inl ⟨7, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (he : Even 723) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 723 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 723 + 2 ∧ (p ≠ q ∨ (723 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 724 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 724 + 2 ∧ (p ≠ q ∨ (724 + 1).Prime)) :=
  Or.inl ⟨3, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (he : Even 725) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 725 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 725 + 2 ∧ (p ≠ q ∨ (725 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 726 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 726 + 2 ∧ (p ≠ q ∨ (726 + 1).Prime)) :=
  Or.inl ⟨3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (he : Even 727) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 727 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 727 + 2 ∧ (p ≠ q ∨ (727 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 728 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 728 + 2 ∧ (p ≠ q ∨ (728 + 1).Prime)) :=
  Or.inl ⟨5, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (he : Even 729) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 729 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 729 + 2 ∧ (p ≠ q ∨ (729 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 730 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 730 + 2 ∧ (p ≠ q ∨ (730 + 1).Prime)) :=
  Or.inl ⟨3, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (he : Even 731) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 731 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 731 + 2 ∧ (p ≠ q ∨ (731 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 732 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 732 + 2 ∧ (p ≠ q ∨ (732 + 1).Prime)) :=
  Or.inl ⟨7, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (he : Even 733) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 733 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 733 + 2 ∧ (p ≠ q ∨ (733 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 734 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 734 + 2 ∧ (p ≠ q ∨ (734 + 1).Prime)) :=
  Or.inl ⟨11, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (he : Even 735) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 735 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 735 + 2 ∧ (p ≠ q ∨ (735 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 736 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 736 + 2 ∧ (p ≠ q ∨ (736 + 1).Prime)) :=
  Or.inl ⟨3, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (he : Even 737) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 737 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 737 + 2 ∧ (p ≠ q ∨ (737 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 738 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 738 + 2 ∧ (p ≠ q ∨ (738 + 1).Prime)) :=
  Or.inl ⟨7, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (he : Even 739) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 739 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 739 + 2 ∧ (p ≠ q ∨ (739 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 740 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 740 + 2 ∧ (p ≠ q ∨ (740 + 1).Prime)) :=
  Or.inl ⟨11, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (he : Even 741) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 741 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 741 + 2 ∧ (p ≠ q ∨ (741 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 742 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 742 + 2 ∧ (p ≠ q ∨ (742 + 1).Prime)) :=
  Or.inl ⟨3, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (he : Even 743) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 743 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 743 + 2 ∧ (p ≠ q ∨ (743 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 744 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 744 + 2 ∧ (p ≠ q ∨ (744 + 1).Prime)) :=
  Or.inl ⟨3, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (he : Even 745) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 745 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 745 + 2 ∧ (p ≠ q ∨ (745 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 746 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 746 + 2 ∧ (p ≠ q ∨ (746 + 1).Prime)) :=
  Or.inl ⟨5, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (he : Even 747) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 747 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 747 + 2 ∧ (p ≠ q ∨ (747 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 748 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 748 + 2 ∧ (p ≠ q ∨ (748 + 1).Prime)) :=
  Or.inl ⟨5, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (he : Even 749) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 749 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 749 + 2 ∧ (p ≠ q ∨ (749 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 750 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 750 + 2 ∧ (p ≠ q ∨ (750 + 1).Prime)) :=
  Or.inl ⟨3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (he : Even 751) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 751 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 751 + 2 ∧ (p ≠ q ∨ (751 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 752 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 752 + 2 ∧ (p ≠ q ∨ (752 + 1).Prime)) :=
  Or.inl ⟨7, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (he : Even 753) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 753 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 753 + 2 ∧ (p ≠ q ∨ (753 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 754 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 754 + 2 ∧ (p ≠ q ∨ (754 + 1).Prime)) :=
  Or.inl ⟨11, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (he : Even 755) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 755 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 755 + 2 ∧ (p ≠ q ∨ (755 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 756 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 756 + 2 ∧ (p ≠ q ∨ (756 + 1).Prime)) :=
  Or.inl ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (he : Even 757) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 757 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 757 + 2 ∧ (p ≠ q ∨ (757 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 758 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 758 + 2 ∧ (p ≠ q ∨ (758 + 1).Prime)) :=
  Or.inl ⟨7, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (he : Even 759) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 759 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 759 + 2 ∧ (p ≠ q ∨ (759 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 760 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 760 + 2 ∧ (p ≠ q ∨ (760 + 1).Prime)) :=
  Or.inl ⟨11, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (he : Even 761) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 761 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 761 + 2 ∧ (p ≠ q ∨ (761 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 762 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 762 + 2 ∧ (p ≠ q ∨ (762 + 1).Prime)) :=
  Or.inl ⟨3, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (he : Even 763) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 763 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 763 + 2 ∧ (p ≠ q ∨ (763 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 764 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 764 + 2 ∧ (p ≠ q ∨ (764 + 1).Prime)) :=
  Or.inl ⟨7, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (he : Even 765) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 765 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 765 + 2 ∧ (p ≠ q ∨ (765 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 766 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 766 + 2 ∧ (p ≠ q ∨ (766 + 1).Prime)) :=
  Or.inl ⟨3, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (he : Even 767) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 767 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 767 + 2 ∧ (p ≠ q ∨ (767 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 768 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 768 + 2 ∧ (p ≠ q ∨ (768 + 1).Prime)) :=
  Or.inl ⟨7, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (he : Even 769) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 769 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 769 + 2 ∧ (p ≠ q ∨ (769 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 770 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 770 + 2 ∧ (p ≠ q ∨ (770 + 1).Prime)) :=
  Or.inl ⟨11, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (he : Even 771) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 771 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 771 + 2 ∧ (p ≠ q ∨ (771 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 772 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 772 + 2 ∧ (p ≠ q ∨ (772 + 1).Prime)) :=
  Or.inl ⟨3, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (he : Even 773) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 773 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 773 + 2 ∧ (p ≠ q ∨ (773 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 774 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 774 + 2 ∧ (p ≠ q ∨ (774 + 1).Prime)) :=
  Or.inl ⟨7, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (he : Even 775) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 775 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 775 + 2 ∧ (p ≠ q ∨ (775 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 776 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 776 + 2 ∧ (p ≠ q ∨ (776 + 1).Prime)) :=
  Or.inl ⟨5, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (he : Even 777) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 777 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 777 + 2 ∧ (p ≠ q ∨ (777 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 778 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 778 + 2 ∧ (p ≠ q ∨ (778 + 1).Prime)) :=
  Or.inl ⟨5, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (he : Even 779) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 779 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 779 + 2 ∧ (p ≠ q ∨ (779 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 780 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 780 + 2 ∧ (p ≠ q ∨ (780 + 1).Prime)) :=
  Or.inl ⟨3, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (he : Even 781) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 781 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 781 + 2 ∧ (p ≠ q ∨ (781 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 782 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 782 + 2 ∧ (p ≠ q ∨ (782 + 1).Prime)) :=
  Or.inl ⟨7, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (he : Even 783) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 783 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 783 + 2 ∧ (p ≠ q ∨ (783 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 784 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 784 + 2 ∧ (p ≠ q ∨ (784 + 1).Prime)) :=
  Or.inl ⟨3, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (he : Even 785) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 785 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 785 + 2 ∧ (p ≠ q ∨ (785 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 786 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 786 + 2 ∧ (p ≠ q ∨ (786 + 1).Prime)) :=
  Or.inl ⟨3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (he : Even 787) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 787 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 787 + 2 ∧ (p ≠ q ∨ (787 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 788 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 788 + 2 ∧ (p ≠ q ∨ (788 + 1).Prime)) :=
  Or.inl ⟨7, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (he : Even 789) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 789 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 789 + 2 ∧ (p ≠ q ∨ (789 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 790 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 790 + 2 ∧ (p ≠ q ∨ (790 + 1).Prime)) :=
  Or.inl ⟨3, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (he : Even 791) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 791 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 791 + 2 ∧ (p ≠ q ∨ (791 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 792 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 792 + 2 ∧ (p ≠ q ∨ (792 + 1).Prime)) :=
  Or.inl ⟨3, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (he : Even 793) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 793 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 793 + 2 ∧ (p ≠ q ∨ (793 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 794 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 794 + 2 ∧ (p ≠ q ∨ (794 + 1).Prime)) :=
  Or.inl ⟨7, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (he : Even 795) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 795 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 795 + 2 ∧ (p ≠ q ∨ (795 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 796 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 796 + 2 ∧ (p ≠ q ∨ (796 + 1).Prime)) :=
  Or.inl ⟨11, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (he : Even 797) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 797 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 797 + 2 ∧ (p ≠ q ∨ (797 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 798 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 798 + 2 ∧ (p ≠ q ∨ (798 + 1).Prime)) :=
  Or.inl ⟨19, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (he : Even 799) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 799 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 799 + 2 ∧ (p ≠ q ∨ (799 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 800 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 800 + 2 ∧ (p ≠ q ∨ (800 + 1).Prime)) :=
  Or.inl ⟨5, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 800 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1
